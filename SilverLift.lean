import Quadratic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The active branch in the comparison-point lift, and the flat curvature
    endpoint of the all-level quadratic-first certificate. -/
namespace SilverDR.Lift
open scoped RealInnerProductSpace BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def raised (g : E → ℝ) (b : ℝ) (z : E) (t : ℝ) := max 0 (g z + b*t)

/-- A horizontal subgradient and the vertical slope support the lifted term.
    D represents its finite domain. -/
theorem raised_support (D : Set E) (g : E → ℝ) (b t : ℝ) (y q : E)
    (active : 0 ≤ g y + b*t) (supp : ∀ z ∈ D, g y + ⟪q,z-y⟫ ≤ g z) :
    ∀ z ∈ D, ∀ v : ℝ,
      raised g b y t + ⟪q,z-y⟫ + b*(v-t) ≤ raised g b z v := by
  intro z hz v
  rw [raised, max_eq_right active]
  apply le_trans _ (le_max_right 0 (g z + b*v))
  linarith [supp z hz]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- For every finite trace a single positive slope makes every prescribed
    second shadow active, including the last query. -/
theorem lift_trace (n : ℕ) (s : ℝ) (hs : 1 ≤ s) (h H : ℕ → ℝ)
    (bound : ∀ i ≤ n, H i ≤ s-1) (last : H n = s-1)
    (step : ∀ i < n, H (i+1) = H i + h i) (g : E → ℝ) (y : ℕ → E) :
    ∃ b : ℝ, 0 < b ∧
      (∀ i ≤ n, raised g b (y i) ((2*s-H i-1)*b) =
        g (y i) + b*((2*s-H i-1)*b)) ∧
      (∀ i < n, (2*s-H (i+1))*b = (2*s-H i)*b +
        h i * (((2*s-H i-1)*b) - ((2*s-H i)*b))) ∧
      (∀ fval radiusSq : ℝ,
        fval + raised g b (y n) ((2*s-H n-1)*b) -
          (radiusSq + (2*s*b)^2)/(4*s) =
        fval + g (y n) - radiusSq/(4*s)) := by
  let S := Finset.range (n+1)
  let b := 1 + ∑ j ∈ S, |g (y j)|
  have sumpos : 0 ≤ ∑ j ∈ S, |g (y j)| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  have act (i : ℕ) (hi : i ≤ n) : 0 ≤ g (y i) + b*((2*s-H i-1)*b) := by
    have hm : i ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have ha : |g (y i)| ≤ ∑ j ∈ S, |g (y j)| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (g (y j))) hm
    have hv : 1 ≤ 2*s-H i-1 := by linarith [bound i hi]
    have hsq : b ≤ b*b := by nlinarith [mul_nonneg hb0.le (sub_nonneg.mpr hb)]
    have hd : 0 ≤ (2*s-H i-1-1)*(b*b) :=
      mul_nonneg (by linarith) (mul_nonneg hb0.le hb0.le)
    have hsum : (∑ j ∈ S, |g (y j)|) ≤ b := by dsimp [b]; linarith
    nlinarith [neg_le_abs (g (y i))]
  refine ⟨b, hb0, fun i hi => max_eq_right (act i hi), ?_, ?_⟩
  · intro i hi
    rw [step i hi]
    ring
  · intro fval radiusSq
    rw [raised, max_eq_right (act n le_rfl), last]
    field_simp [show s ≠ 0 by linarith]
    ring

def flatEnergy (s w e d : ℝ) : ℝ := (e^2-w^2+(s^2-1)*d^2)/2

/-- The mass-s silver block at zero first curvature closes exactly. -/
theorem flat_join (s w e d m z : ℝ) :
    let h := 1+s*(rho-2)
    let u := m-h*z-e
    flatEnergy s w m z + rho^2*flatEnergy s (m-h*z) e d +
      rho*((m-z)+(e-d))*u + rho*((m-z)-(e-d))*d +
      s*((e-d)-(m-z))*z-h*(m-z)*z = flatEnergy (rho*s) w e d := by
  dsimp [flatEnergy]
  linear_combination -(d^2 - 2*d*z*s-e^2+2*e*z*s+z^2*rho^2*s^2-
    2*z^2*rho*s^2+2*z^2*rho*s+z^2*s^2-2*z^2*s+z^2-
    2*z*m*rho*s+2*z*m*s-2*z*m+m^2)/2 * rho_sq

theorem flat_terminal (s w e d : ℝ) :
    w^2/2 + flatEnergy s w e d - (s+1)*(e-d)*d = (e-(s+1)*d)^2/2 := by
  unfold flatEnergy
  ring

def hingeLoss (c : ℝ) : ℝ :=
  let h := rho-1
  let y₀ := 1-c-h/2
  let q₀ := h/2-c
  let y₁ : ℝ := -2
  let q₁ : ℝ := 2
  let y₂ := -4+2*h
  let q₂ := -2*h
  1/2 + rho*(y₀-y₁)*q₁ + (y₁-y₀)*q₀ - rho^2*y₂*q₂ +
    rho*h*(y₁-y₂)*q₂ - rho*h*y₂*q₂ - rho*y₁*q₁ -
    h*y₀*q₀ - 2*y₁*q₁ - h*y₂*q₂

/-- The internal weights have negative remainder for a squared hinge.
    Its putative second-term subgradients violate monotonicity. -/
theorem hinge_obstruction (c : ℝ) (hc : 0 < c) :
    hingeLoss c = (2-rho)*c-rho*c^2 ∧ hingeLoss c < 0 := by
  have eqn : hingeLoss c = (2-rho)*c-rho*c^2 := by
    dsimp [hingeLoss]
    linear_combination (12*rho^2-95*rho/4+5/2)*rho_sq
  refine ⟨eqn, eqn.trans_lt ?_⟩
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr rho_gt_two) hc,
    mul_nonneg rho_pos.le (sq_nonneg c)]

/-- Shifting the common zero to the final projection on its zero ray.
    The aggregate S is the sum of the weighted splitting residuals. -/
theorem ray_recenter (w S u : E) (c : ℝ) (hu : ‖u‖ = 1) :
    let a := ⟪w-S,u⟫
    2*(c-⟪S,a • u⟫) - ‖w-a • u‖^2 = 2*c + a^2 - ‖w‖^2 := by
  dsimp
  have unit : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u w, unit]
  ring

/-- Local interpolation lower bounds sum along any finite directed path. -/
theorem path_lower (v e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, e i ≤ v (i+1)-v i) :
    ∑ i ∈ Finset.range n, e i ≤ v n-v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have prev := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    linarith [h n (Nat.lt_succ_self n)]

/-- Interpolation and convexity on the chord from the terminal state to its gradient. -/
theorem chord_gradient (θ P d₂ wd change atChord : ℝ)
    (upper : atChord ≤ (1-θ)*P+θ*d₂/2)
    (lower : P+θ*(d₂-wd)+change/2 ≤ atChord) :
    change ≤ 2*θ*(wd-d₂/2-P) := by
  linarith

/-- A bound on the mixed integral absorbs the terminal Bregman divergence. -/
theorem envelope_loss (A W c B K : ℝ)
    (hB : B ≤ 3*A/2) (hK : A-c ≤ K)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hc : c^2 ≤ 2*A*W/3) :
    B-2*K ≤ 4*W/3 := by
  have hy : 2*c ≤ A/2+4*W/3 := by
    by_contra! hn
    have hp : 0 < (2*c-(A/2+4*W/3))*(2*c+(A/2+4*W/3)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (A/2-4*W/3)]
  linarith

/-- The gradient-descent history margin controls both terminal error terms. -/
theorem conservative_margin (s V J W B K P d₂ R : ℝ)
    (hs : 13/3 ≤ s) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    (variation : W ≤ 2*V/(3*s^2)+2*J/s)
    (loss : B-2*K ≤ 4*W/3)
    (history : 4*s*(P-d₂/2)+V+2*(s+1)*J ≤ R) :
    4*s*(P-d₂/2+B-2*K) ≤ R := by
  have hs0 : 0 < s := by linarith
  have hv := (le_div_iff₀ (show 0 < 3*s^2 by positivity)).mp
    (show W-2*J/s ≤ 2*V/(3*s^2) by linarith)
  have hx : (W-2*J/s)*(3*s^2) = 3*s^2*W-6*s*J := by
    field_simp
    ring
  rw [hx] at hv
  have hmul := mul_le_mul_of_nonneg_left loss (show 0 ≤ 12*s^2 by positivity)
  have h1 : 0 ≤ (9*s-32)*V := mul_nonneg (by linarith) hV
  have h2 : 0 ≤ s*((6*s-26)*J) :=
    mul_nonneg hs0.le (mul_nonneg (by linarith) hJ)
  have hb : 4*s*(B-2*K) ≤ V+2*(s+1)*J := by
    apply le_of_mul_le_mul_left _ (by exact lt_of_lt_of_le hs0 (show s ≤ 9*s by linarith))
    nlinarith
  linarith

/-- The supporting half-space gives quantitative uniqueness of the projection. -/
theorem vertex_nearest (z u v : E) (support : 0 ≤ ⟪z-u,u-v⟫) :
    ‖z-u‖^2 + ‖u-v‖^2 ≤ ‖z-v‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_comm u z, real_inner_comm v z, real_inner_comm v u] at *
  linarith

/-- The exact leading and fourth-order terms of the auxiliary vertex margin. -/
theorem parabolic_support (ε R a b u v : ℝ) (hR : R ≠ 0) :
    (ε*(1+a/R)*u-ε*u)*(ε*u-ε*v) +
      (-a+ε^2*b-ε^2*u^2/(2*R))*(ε^2*u^2/(2*R)-ε^2*v^2/(2*R)) =
    ε^2*a*(u-v)^2/(2*R) + ε^4*(b-u^2/(2*R))*(u^2-v^2)/(2*R) := by
  field_simp
  ring

/-- The finite cross-ray test controls every nonnegative rescaling of a support. -/
theorem radial_support {a b z t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : z ≤ 0 ∨ z^2 ≤ a*b) : 0 ≤ a*t^2-2*z*t+b := by
  rcases h with hz | hz
  · nlinarith [mul_nonneg ha (sq_nonneg t), mul_nonpos_of_nonpos_of_nonneg hz ht]
  · by_cases hzero : a = 0
    · subst a
      have hzz : z = 0 := by nlinarith [sq_nonneg z]
      simp [hzz, hb]
    · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      apply nonneg_of_mul_nonneg_right _ hpos
      nlinarith [sq_nonneg (a*t-z)]

/-- Normalized return amplitude after joining two copies of a ray block. -/
theorem return_mass (ρ s rate a : ℝ) (hρ : ρ ≠ 0) (hs : s ≠ 0) (hrate : rate ≠ 0) :
    rate*(ρ*s)*(a^2*(rate*(1+s/ρ)-1)) =
      (1-ρ*(1-rate)/(rate*s))*(rate*s*a)^2 := by
  field_simp
  ring

theorem dyadic_square_growth (v : ℕ → ℝ) (hv : 0 ≤ v 0)
    (step : ∀ j, (v j)^2 ≤ v (j+1)) (k : ℕ) : (v 0)^(2^k) ≤ v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, pow_mul]
    have hn : 0 ≤ (v 0)^(2^k) := pow_nonneg hv _
    have hprod := mul_nonneg (sub_nonneg.mpr ih)
      (show 0 ≤ v k+(v 0)^(2^k) by linarith)
    exact le_trans (by nlinarith : ((v 0)^(2^k))^2 ≤ (v k)^2) (step k)

#print axioms radial_support
/-- For order-preserving cone maps, a single subinvariant input controls every dyadic join. -/
theorem cone_return_persistence {X : Type*} [Preorder X]
    (P C : ℕ → X → X) (v : X)
    (hP : ∀ j, Monotone (P j)) (hC : ∀ j, Monotone (C j))
    (larger : ∀ j x, C 0 x ≤ C j x)
    (join : ∀ j x, P (j+1) x = P j (C j (P j x)))
    (entry : v ≤ C 0 (P 0 v)) (k : ℕ) : P 0 v ≤ P k v := by
  induction k with
  | zero => exact le_rfl
  | succ j ih =>
    rw [join]
    exact le_trans ih (hP j (le_trans entry
      (le_trans (larger j (P 0 v)) (hC j ih))))

#print axioms cone_return_persistence

/-- Any separating vector gives a lower bound on every squared distance to a hull. -/
theorem hull_separator (t v : E) : 2*⟪t,v⟫ - ‖t‖^2 ≤ ‖v‖^2 := by
  have hv := sq_nonneg ‖v-t‖
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_comm v t] at *
  linarith

/-- The comparison-gradient cost completed about its unconstrained minimizer. -/
theorem comparison_gradient_cost (b m : E) (κ c : ℝ) :
    (κ^2+c)*(‖b-κ • m‖^2+c*‖m‖^2) =
      c*‖b‖^2 + ‖(κ^2+c) • m-κ • b‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm m b]
  ring

/-- Exact squared-distance loss from using a different multiple of a height-M generator. -/
theorem cone_ray_cost (v b : E) (M e r best : ℝ)
    (normal : best*(‖b‖^2+M^2) = ⟪v,b⟫+M*(M+e)) :
    ‖v-r • b‖^2+(M+e-r*M)^2 =
      ‖v-best • b‖^2+(M+e-best*M)^2+(‖b‖^2+M^2)*(r-best)^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm b v] at *
  linear_combination 2*(r-best)*normal

/-- Exact affine-height cancellation when both query slopes are centered. -/
theorem first_query_cancel (q y a m : E) (s : ℝ) :
    4*s*⟪q,y-s • q-(a-(2*s) • q)⟫ - ‖a+m-(2*s) • q‖^2 =
      4*s*⟪q,y+m⟫ - ‖a+m‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a q, real_inner_comm m q]
  ring

theorem centered_time_gap (δ c u v : ℝ) :
    δ*(u-c)^2/2-δ*(v-c)^2/2-δ*(v-c)*(u-v) = δ*(u-v)^2/2 := by ring

#print axioms first_query_cancel
#print axioms centered_time_gap
#print axioms hull_separator
#print axioms comparison_gradient_cost
#print axioms cone_ray_cost
#print axioms return_mass
#print axioms dyadic_square_growth
#print axioms vertex_nearest
#print axioms parabolic_support
#print axioms chord_gradient
#print axioms envelope_loss
#print axioms conservative_margin
#print axioms ray_recenter
#print axioms path_lower
#print axioms raised_support
#print axioms lift_trace
#print axioms flat_join
#print axioms flat_terminal
#print axioms hinge_obstruction
end
end SilverDR.Lift
