import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Algebraic parts of the silver DRS analysis, over the reals with kernel-checked tactics. -/
namespace SilverDR
noncomputable section
open scoped RealInnerProductSpace

def rho : ℝ := 1 + Real.sqrt 2
theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem rho_sq : rho ^ 2 = 2 * rho + 1 := by unfold rho; nlinarith [sqrt_two_sq]
theorem rho_gt_two : 2 < rho := by
  unfold rho
  have h : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith
theorem rho_pos : 0 < rho := by linarith [rho_gt_two]

/-- The middle step is 1 + ρ^(k−1), also for k=0 since ρ−2=1/ρ. -/
def schedule : ℕ → List ℝ
  | 0 => []
  | k + 1 => schedule k ++ (1 + rho ^ k * (rho - 2)) :: schedule k

theorem schedule_mass (k : ℕ) : (schedule k).sum + 1 = rho ^ k := by
  induction k with
  | zero => simp [schedule]
  | succ k ih =>
    simp only [schedule, List.sum_append, List.sum_cons, pow_succ]
    linarith only [ih, show rho ^ k * (rho - 2) = rho ^ k * rho - 2 * rho ^ k by ring]

theorem schedule_length (k : ℕ) : (schedule k).length + 1 = 2 ^ k := by
  induction k with
  | zero => simp [schedule]
  | succ k ih =>
    simp only [schedule, List.length_append, List.length_cons, pow_succ]
    omega

theorem schedule_nonneg (k : ℕ) : ∀ h ∈ schedule k, 0 ≤ h := by
  induction k with
  | zero => simp [schedule]
  | succ k ih =>
    intro h hh
    rcases List.mem_append.mp hh with first | rest
    · exact ih h first
    · rcases List.mem_cons.mp rest with rfl | last
      · have hρ : 0 ≤ rho - 2 := by linarith [rho_gt_two]
        exact add_nonneg zero_le_one (mul_nonneg (pow_nonneg rho_pos.le _) hρ)
      · exact ih h last

/-- The defining variational property of prox on the line, with parameter one. -/
def IsProx (g : ℝ → ℝ) (w y : ℝ) : Prop :=
  ∀ z, g y + (y-w)^2 / 2 ≤ g z + (z-w)^2 / 2

def soft (c w : ℝ) : ℝ := max (w-c) 0 - max (-w-c) 0

theorem soft_of_ge {c w : ℝ} (hc : 0 ≤ c) (hw : c ≤ w) : soft c w = w-c := by
  simp [soft, max_eq_left (sub_nonneg.mpr hw), max_eq_right (by linarith : -w-c ≤ 0)]

theorem prox_abs_on_ray {c w : ℝ} (hc : 0 ≤ c) (hw : c ≤ w) :
    IsProx (fun z => c * |z|) w (soft c w) := by
  rw [soft_of_ge hc hw]
  intro z
  dsimp only
  rw [abs_of_nonneg (sub_nonneg.mpr hw)]
  nlinarith [mul_nonneg hc (show 0 ≤ |z| - z by linarith [le_abs_self z]),
    sq_nonneg (z-(w-c))]

/-- Soft thresholding is the actual proximal minimizer at every input. -/
theorem prox_abs {c : ℝ} (hc : 0 ≤ c) (w : ℝ) :
    IsProx (fun z => c * |z|) w (soft c w) := by
  by_cases pos : c ≤ w
  · exact prox_abs_on_ray hc pos
  by_cases neg : c ≤ -w
  · intro z
    have h := prox_abs_on_ray hc neg (-z)
    have odd : soft c (-w) = -soft c w := by simp [soft]
    dsimp only at h ⊢
    rw [odd, abs_neg, abs_neg] at h
    linarith only [h, show (-soft c w - -w)^2 = (soft c w-w)^2 by ring,
      show (-z - -w)^2 = (z-w)^2 by ring]
  · have mid : soft c w = 0 := by
      simp [soft, max_eq_right (by linarith : w-c ≤ 0),
        max_eq_right (by linarith : -w-c ≤ 0)]
    have wc : |w| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩
    intro z
    rw [mid]
    dsimp only
    rw [abs_zero, mul_zero]
    have h := le_abs_self (w*z)
    rw [abs_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right wc (abs_nonneg z), sq_nonneg z]

theorem prox_zero (w : ℝ) : IsProx (fun _ => 0) w w := by
  intro z
  nlinarith [sq_nonneg (z-w)]

/-- For f=0, DRS has x=w and y=prox_g(w). This recursion returns the final shadow y. -/
def absShadow (c w : ℝ) : List ℝ → ℝ
  | [] => soft c w
  | h :: hs => absShadow c (w + h * (soft c w - w)) hs

theorem abs_shadow_value (steps : List ℝ) (c w : ℝ) (hc : 0 ≤ c)
    (hn : ∀ h ∈ steps, 0 ≤ h) (hw : c * (1 + steps.sum) ≤ w) :
    absShadow c w steps = w - c * (1 + steps.sum) := by
  induction steps generalizing w with
  | nil =>
    simp only [List.sum_nil, add_zero, mul_one] at hw ⊢
    exact soft_of_ge hc hw
  | cons h tail ih =>
    have h0 := hn h (by simp)
    have ht : ∀ x ∈ tail, 0 ≤ x := fun x hx => hn x (by simp [hx])
    have st : 0 ≤ tail.sum := List.sum_nonneg ht
    simp only [List.sum_cons] at hw ⊢
    have wc : c ≤ w := by nlinarith [mul_nonneg hc h0, mul_nonneg hc st]
    rw [absShadow, soft_of_ge hc wc, ih _ ht]
    · ring
    · nlinarith

/-- Attainment for the *actual* last DRS shadow at every dyadic horizon. The initial point
is 2ρ^k, the optimal fixed point is 0, and g(z)=|z|. -/
theorem silver_attainment (k : ℕ) :
    4 * rho ^ k * |absShadow 1 (2 * rho ^ k) (schedule k)| = (2 * rho ^ k)^2 := by
  have m := schedule_mass k
  have pos := pow_pos rho_pos k
  have room : 1 * (1 + (schedule k).sum) ≤ 2 * rho ^ k := by linarith
  rw [abs_shadow_value _ _ _ zero_le_one (schedule_nonneg k) room]
  rw [show 2 * rho ^ k - 1 * (1 + (schedule k).sum) = rho ^ k by linarith,
    abs_of_pos pos]
  ring

/-- The terminal implication used with a centered, 1-smooth convex envelope. The scalar
assumptions are respectively its joint silver potential, its interpolation inequality at the
optimum, a Gram square, and the comparison to the original DRS objective. -/
theorem terminal_transfer {s initial dist grad cross gap shadow : ℝ}
    (hs : 0 ≤ s)
    (potential : dist + s*(s-1)*grad + 2*(s-1)*gap ≤ initial)
    (interpolation : gap ≤ cross - grad/2)
    (square : 0 ≤ dist - 2*(s+1)*cross + (s+1)^2*grad)
    (output : shadow ≤ gap - grad/2) : 4*s*shadow ≤ initial := by
  nlinarith [mul_nonneg (show 0 ≤ 2*(s+1) by linarith) (sub_nonneg.mpr interpolation),
    mul_nonneg (show 0 ≤ 4*s by linarith) (sub_nonneg.mpr output)]

/-- One spectral coordinate in the quadratic envelope. The conjugate equality at the
prox point cancels g(y) before this identity is applied. -/
theorem envelope_coordinate {h r w x y : ℝ} (hx : (1+h)*x=w) (hr : (1+h)*r=1-h) :
    r*w*x/2 - r*w*y + y^2/2 - h*y^2/2 = (1-h)*(x-y)^2/2 := by
  have e : r*w = (1-h)*x := by rw [← hx, ← hr]; ring
  rw [e]
  ring

theorem gradient_correction {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (e : (1+h)*r=1-h) :
    r ≤ 1-h := by nlinarith [mul_nonneg hh hr]

/-- For a scalar pair, a and b are the derivatives of the first and second shadows with
respect to the input w. If the slope b is negative, nonexpansiveness
of prox g gives b ≥ 2a-1. The secant slope of f' lies in [0,2]. -/
theorem scalar_shadow_coefficient {a b slope : ℝ}
    (alo : 1/3 ≤ a) (ahi : a ≤ 1) (slo : 0 ≤ slope) (shi : slope ≤ 2)
    (reverse : b < 0 → 2*a-1 ≤ b) : 0 ≤ 1-a+slope*b := by
  rcases le_or_gt 0 b with hb | hb
  · linarith [mul_nonneg slo hb]
  · have h := reverse hb
    nlinarith [mul_nonneg (sub_nonneg.mpr shi) (neg_nonneg.mpr hb.le)]

theorem scalar_shadow_derivative {a b slope d : ℝ} :
    d*(1-(a-b)) - (1-slope)*d*b = d*(1-a+slope*b) := by ring

/-- The objective gap for constant relaxation on the absolute-value witness, started at one. -/
theorem constant_abs_witness (m : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    let a := 1/(2*(1+(m:ℝ)*h))
    a * |absShadow a 1 (List.replicate m h)| = 1/(4*(1+(m:ℝ)*h)) := by
  let a : ℝ := 1/(2*(1+(m:ℝ)*h))
  change a * |absShadow a 1 (List.replicate m h)| = _
  have hs : (List.replicate m h).sum = (m:ℝ)*h := by simp [nsmul_eq_mul]
  have den : 0 < 1+(m:ℝ)*h := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have e : a*(1+(m:ℝ)*h) = 1/2 := by dsimp [a]; field_simp; ring
  have allh : ∀ t ∈ List.replicate m h, 0 ≤ t := by
    intro t ht
    have eq := List.eq_of_mem_replicate ht
    simpa [eq] using hh
  rw [abs_shadow_value _ _ _ ha allh (by rw [hs,e]; norm_num), hs, e]
  rw [abs_of_nonneg (by norm_num)]
  dsimp [a]
  field_simp
  ring

theorem quadratic_prox (m w : ℝ) (hm : 0 ≤ m) :
    IsProx (fun z => m*z^2) w (w/(1+2*m)) := by
  set y := w/(1+2*m) with defy
  have den : 0 < 1+2*m := by linarith
  have stat : w = y*(1+2*m) := by rw [defy, div_mul_cancel₀ _ den.ne']
  intro z
  dsimp only
  conv => lhs; rw [stat]
  conv => rhs; rw [stat]
  nlinarith [mul_nonneg (show 0 ≤ m+1/2 by linarith) (sq_nonneg (z-y))]

/-- DRS with f=0 and g(x)=m*x², after t updates and one last proximal query. -/
def quadShadow (m h w : ℝ) : ℕ → ℝ
  | 0 => w/(1+2*m)
  | t+1 => quadShadow m h (w+h*(w/(1+2*m)-w)) t

theorem quad_shadow_value (m h w : ℝ) (hm : 0 ≤ m) (t : ℕ) :
    quadShadow m h w t = w*(1-2*m*h/(1+2*m))^t/(1+2*m) := by
  have den : 0 < 1+2*m := by linarith
  induction t generalizing w with
  | zero => simp [quadShadow]
  | succ t ih =>
    rw [quadShadow, ih, pow_succ]
    have e : w+h*(w/(1+2*m)-w) = w*(1-2*m*h/(1+2*m)) := by field_simp; ring
    rw [e]
    ring

/-- At radius and prox parameter one, at least one of two true scalar DRS runs has gap
at least 1/(8N), with N=m+1. This includes relaxations tuned to the horizon. -/
theorem constant_relaxation_lower (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 ≤ h) :
    let a := 1/(2*(1+(m:ℝ)*h))
    1/(8*((m:ℝ)+1)) ≤ a * |absShadow a 1 (List.replicate m h)| ∨
    1/(8*((m:ℝ)+1)) ≤ (m:ℝ) * (quadShadow m h 1 m)^2 := by
  dsimp only
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mn : (0:ℝ) ≤ m := by linarith
  have d : 0 < 1+2*(m:ℝ) := by linarith
  rcases le_or_gt ((m:ℝ)*h) (1+2*(m:ℝ)) with small | large
  · left
    rw [constant_abs_witness m h hh]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · right
    rw [quad_shadow_value _ _ _ mn m, one_mul]
    let r := 1-2*(m:ℝ)*h/(1+2*(m:ℝ))
    have rge : 1 ≤ -r := by
      dsimp [r]
      have aux : 2 ≤ 2*(m:ℝ)*h/(1+2*(m:ℝ)) := (le_div_iff₀ d).2 (by linarith)
      linarith
    have pge : (1:ℝ) ≤ (-r)^m := one_le_pow₀ rge
    have ge : 1 ≤ (r^m)^2 := by
      calc 1 ≤ ((-r)^m)^2 := one_le_pow₀ pge
           _ = (r^m)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul, neg_sq, ← pow_mul, Nat.mul_comm, pow_mul]
    change 1/(8*((m:ℝ)+1)) ≤ (m:ℝ) * (r^m/(1+2*(m:ℝ)))^2
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have gain := mul_nonneg (mul_nonneg mn (sub_nonneg.mpr ge))
      (show 0 ≤ 8*((m:ℝ)+1) by positivity)
    nlinarith only [gain, m1, sq_nonneg (m:ℝ)]

section Isotropic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Terminal comparison for a second term κ‖y‖²/2 with a=1/(1+κ).
Here w=x+p, p=∇f(x), y=a(x-p), and d=(1-a)x+ap. The identity
κa²=a(1-a) accounts for the quadratic objective in the left side. -/
theorem isotropic_shadow (f : E → ℝ) (x p : E) (a : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (fz : f 0 = 0)
    (support : ∀ z, f x + ⟪p,z-x⟫ ≤ f z)
    (upper : ∀ z, f z ≤ f x + ⟪p,z-x⟫ + ⟪z-x,z-x⟫)
    (segment : ∀ z, f (a • z) ≤ a * f z) :
    f (a • (x-p)) + a*(1-a)*⟪x-p,x-p⟫/2 ≤
      (1-a)*⟪x+p,x+p⟫/2 + (2*a-1)*(f x+⟪p,p⟫/2)
       - ⟪(1-a) • x+a • p,(1-a) • x+a • p⟫/2 := by
  have hx := support 0
  rw [fz, zero_sub, inner_neg_right] at hx
  have hstep := upper (x-p)
  rw [show x-p-x = -p by abel, inner_neg_right, inner_neg_left, inner_neg_right] at hstep
  have hval : f (a • (x-p)) ≤ a * f x :=
    (segment (x-p)).trans (mul_le_mul_of_nonneg_left (by linarith) ha)
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm p x]
  nlinarith only [hval, mul_nonneg (sub_nonneg.mpr ha1)
    (show 0 ≤ ⟪p,x⟫ - f x by linarith)]

end Isotropic

/-- The determinant of the two-by-two form for a spectral coordinate of the
quadratic first term when its normalized curvature is at least one. -/
theorem reflected_determinant {h t a : ℝ} (ht : (h+1)*t=h-1) :
    h*t*(1+2*a-a*h-t) - (t*(1+(h+1)*a))^2 =
    t*(1+a)*(1-(h^2-1)*a) := by
  have e' : t*(1+(h+1)*a) = t+(h-1)*a := by
    calc _ = t + ((h+1)*t)*a := by ring
         _ = _ := by rw [ht]
  rw [e']
  have z : ((h-1)*a^2-t)*(h*t+t-h+1)=0 := by
    rw [show h*t+t-h+1=0 by linarith only [ht], mul_zero]
  linarith only [z]

theorem reflected_coordinate {h t a : ℝ} (hh : 1 ≤ h) (ht0 : 0 ≤ t) (ha : 0 ≤ a)
    (ht : (h+1)*t=h-1) (cap : 0 ≤ 1-(h^2-1)*a) (x y : ℝ) :
    0 ≤ h*t*x^2+2*t*(1+(h+1)*a)*x*y+(1+2*a-a*h-t)*y^2 := by
  by_cases tz : t=0
  · subst t
    have heq : h=1 := by linarith only [ht]
    subst h
    nlinarith only [mul_nonneg (show 0 ≤ 1+a by linarith) (sq_nonneg y)]
  · have pos : 0 < h*t := mul_pos (by linarith) (lt_of_le_of_ne ht0 (Ne.symm tz))
    let b := t*(1+(h+1)*a)
    let c := 1+2*a-a*h-t
    have det : 0 ≤ h*t*c-b^2 := by
      dsimp [b,c]
      rw [reflected_determinant ht]
      positivity
    have square : 0 ≤ (h*t*x+b*y)^2 + (h*t*c-b^2)*y^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg det (sq_nonneg y))
    have scaled : 0 ≤ (h*t)*(h*t*x^2+2*t*(1+(h+1)*a)*x*y+c*y^2) := by
      calc 0 ≤ (h*t*x+b*y)^2+(h*t*c-b^2)*y^2 := square
           _ = _ := by dsimp [b]; ring
    exact nonneg_of_mul_nonneg_right scaled pos

/-- For f(z₁,z₂)=z₁²/2, g the diagonal-line indicator, and w¹=(1,2),
the unweighted joint potential exceeds the initial squared norm after one update. -/
theorem joint_potential_obstruction :
    let h := Real.sqrt 2
    let w₁ := 1+h/2
    let w₂ := 2-h
    let y := 1-h/2
    let d₁ := w₁/2-y
    let d₂ := w₂-y
    w₁^2+w₂^2+(rho^2-1)*(d₁^2+d₂^2)+2*(rho-1)*(y^2/2)-5 =
      3*(h-1)/4 := by
  dsimp only
  unfold rho
  have cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sqrt_two_sq]
  have fourth : Real.sqrt 2 ^ 4 = 4 := by
    rw [show 4 = 2*2 by decide, pow_mul, sqrt_two_sq]
    norm_num
  ring_nf
  linarith only [sqrt_two_sq, cube, fourth]

/-- The endpoint square absorbs the smooth upper-model error of a common first gradient. -/
private theorem common_gradient_square {s L P D : ℝ} (hs : rho ≤ s) (hl : L ≤ 2)
    (hp : 0 ≤ P) (hd : 0 ≤ D) :
    4*s*(L/2*D^2+(P*D)/(s+1)) ≤ (s+1)^2*D^2+P^2 := by
  have sp : 0 < s := lt_of_lt_of_le rho_pos hs
  have den : 0 < s+1 := by linarith
  have base : 2*s ≤ (s-1)*(s+1) := by
    nlinarith only [rho_sq, mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ s+rho-2 by linarith [rho_gt_two])]
  have ratio : 4*s/(s+1) ≤ 2*(s-1) := (div_le_iff₀ den).2 (by linarith only [base])
  have curvature := mul_nonneg (mul_nonneg (show 0 ≤ 2*s by positivity)
    (sub_nonneg.mpr hl)) (sq_nonneg D)
  have cross := mul_le_mul_of_nonneg_right ratio (mul_nonneg hp hd)
  calc
    _ = 2*s*L*D^2+(4*s/(s+1))*(P*D) := by ring
    _ ≤ 4*s*D^2+(2*(s-1))*(P*D) := by nlinarith only [cross, curvature]
    _ ≤ _ := by nlinarith only [sq_nonneg ((s-1)*D-P)]

/-- For a first gradient constant along the proximal queries, a comparator inequality
for relaxed proximal point implies the DRS bound. The comparator may fail to minimize
the tilted second term. The hypotheses on f are its centered convex and smooth models. -/
theorem common_gradient_terminal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (x₀ x p D y : E) (gY : ℝ) {s L : ℝ} (hs : rho ≤ s) (hl : L ≤ 2)
    (convex : ∀ (u v : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
      f (a • u+b • v) ≤ a*f u+b*f v)
    (model₀ : ∀ u, f u ≤ L/2*‖u‖^2)
    (modelX : ∀ u, f (x+u) ≤ f x+⟪p,u⟫+L/2*‖u‖^2)
    (tangent : f x ≤ ⟪p,x⟫) (monotone : 0 ≤ ⟪x₀,p⟫)
    (shadow : y = (s/(s+1)) • x+D)
    (proximal : 4*s*(gY+⟪p,y⟫)+(s+1)^2*‖D‖^2 ≤ ‖x₀‖^2) :
    4*s*(f y+gY) ≤ ‖x₀+p‖^2 := by
  have sp : 0 < s := lt_of_lt_of_le rho_pos hs
  let a := s/(s+1)
  let b := 1/(s+1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b=1 := by dsimp [a,b]; field_simp
  have hy : a • (x+D)+b • D = y := by
    rw [smul_add, add_assoc, ← add_smul, hab, one_smul, shadow]
  have blend := convex (x+D) D a b ha hb hab
  rw [hy] at blend
  have iy : ⟪p,y⟫ = a*⟪p,x⟫+⟪p,D⟫ := by
    rw [shadow, inner_add_right, real_inner_smul_right]
  have bdef : b = 1-a := by linarith only [hab]
  have aes := mul_le_mul_of_nonneg_left (le_trans (modelX D)
    (add_le_add_right (add_le_add_right tangent _) _)) ha
  have bes := mul_le_mul_of_nonneg_left (model₀ D) hb
  have lower := (abs_le.mp (abs_real_inner_le_norm p D)).1
  have term := mul_le_mul_of_nonneg_left (show -⟪p,D⟫ ≤ ‖p‖*‖D‖ by linarith) hb
  have upper : f y-⟪p,y⟫ ≤ L/2*‖D‖^2+b*(‖p‖*‖D‖) := by
    rw [iy]
    rw [bdef] at blend bes term ⊢
    nlinarith only [blend,aes,bes,term]
  have held := mul_le_mul_of_nonneg_left upper (show 0 ≤ 4*s by positivity)
  have fold : b*(‖p‖*‖D‖) = ‖p‖*‖D‖/(s+1) := by dsimp [b]; ring
  rw [fold] at held
  have budget := common_gradient_square hs hl (norm_nonneg p) (norm_nonneg D)
  rw [norm_add_sq_real]
  linarith only [held,budget,proximal,monotone]

#print axioms common_gradient_terminal

#print axioms isotropic_shadow
#print axioms reflected_determinant
#print axioms reflected_coordinate
#print axioms joint_potential_obstruction
#print axioms silver_attainment
#print axioms prox_abs
#print axioms terminal_transfer
#print axioms constant_relaxation_lower
#print axioms envelope_coordinate
#print axioms scalar_shadow_coefficient
end
end SilverDR
