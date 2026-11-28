import OneQuery
import TwoQueries
import SilverTheory
import Mathlib.Tactic.Module

/-! An all-level bound for silver DRS on a strongly convex first term.
The proximal parameter is one after centering. The last shadow is evaluated independently
of the distance bound using the one-query SOS theorem. -/
namespace SilverContractive
noncomputable section
open scoped RealInnerProductSpace
open SilverDR
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def factor (h : ℝ) := |1-h/2|+h/4
def blockFactor (k : ℕ) := ((schedule k).map factor).prod

private theorem factor_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ factor h :=
  add_nonneg (abs_nonneg _) (by positivity)

private theorem listFactor_nonneg (xs : List ℝ) (hn : ∀ h ∈ xs, 0 ≤ h) :
    0 ≤ (xs.map factor).prod := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    exact mul_nonneg (factor_nonneg (hn _ (by simp))) (ih (fun t ht => hn t (by simp [ht])))

private theorem blockFactor_nonneg (k : ℕ) : 0 ≤ blockFactor k :=
  listFactor_nonneg _ (schedule_nonneg k)

private theorem block_succ (k : ℕ) :
    blockFactor (k+1) = (blockFactor k)^2*factor (1+rho^k*(rho-2)) := by
  simp [blockFactor,schedule,List.map_append,List.prod_append]
  ring

private theorem silver_factor_base : rho^3*blockFactor 3 ≤ 1 := by
  have rr : rho*(rho-2)=1 := by nlinarith only [rho_sq]
  have rr₂ : rho^2*(rho-2)=rho := by
    calc _ = rho*(rho*(rho-2)) := by ring
         _ = _ := by rw [rr,mul_one]
  have root := Real.sqrt_nonneg 2
  have sq := sqrt_two_sq
  have lo : 2414/1000 ≤ rho := by unfold rho; nlinarith
  have hi : rho ≤ 2415/1000 := by unfold rho; nlinarith
  have c₀ : factor (rho-1)=(5-rho)/4 := by
    rw [factor,abs_of_nonneg (by linarith : 0 ≤ 1-(rho-1)/2)]
    ring
  have c₁ : factor 2=1/2 := by norm_num [factor]
  have c₂ : factor (1+rho)=(3*rho-1)/4 := by
    rw [factor,abs_of_nonpos (by linarith : 1-(1+rho)/2 ≤ 0)]
    ring
  have v : blockFactor 3=((5-rho)/4)^4*(3*rho-1)/16 := by
    rw [block_succ 2,block_succ 1,block_succ 0,rr₂,pow_one,rr,pow_zero,one_mul,
        show 1+(rho-2)=rho-1 by ring,show (1:ℝ)+1=2 by norm_num,c₀,c₁,c₂]
    norm_num [blockFactor,schedule]
    ring
  rw [v]
  have g₁ : 0 ≤ 3*rho-1 := by linarith
  have g₂ : 0 ≤ (5-rho)/4 := by linarith
  have g₃ : 0 ≤ rho := rho_pos.le
  calc rho^3*(((5-rho)/4)^4*(3*rho-1)/16)
      ≤ (2415/1000:ℝ)^3*(((5-2414/1000)/4)^4*(3*(2415/1000)-1)/16) := by
        gcongr
    _ ≤ 1 := by norm_num

theorem silver_factor (j : ℕ) : rho^(j+3)*blockFactor (j+3) ≤ 1 := by
  induction j with
  | zero => exact silver_factor_base
  | succ j ih =>
    let k := j+3
    change rho^k*blockFactor k ≤ 1 at ih
    change rho^(k+1)*blockFactor (k+1) ≤ 1
    have rr : rho*(rho-2)=1 := by nlinarith only [rho_sq]
    have rk : rho ≤ rho^k := by
      calc rho = rho^1 := (pow_one _).symm
           _ ≤ rho^k := pow_le_pow_right₀ (by linarith [rho_gt_two]) (by dsimp [k]; omega)
    have middle : 1 ≤ rho^k*(rho-2) := by
      calc 1 = rho*(rho-2) := rr.symm
           _ ≤ _ := mul_le_mul_of_nonneg_right rk (by linarith [rho_gt_two])
    have mid : factor (1+rho^k*(rho-2)) ≤ rho^k*(rho-2) := by
      rw [factor,abs_of_nonpos (by linarith : 1-(1+rho^k*(rho-2))/2 ≤ 0)]
      linarith
    have p := pow_pos rho_pos k
    have q := blockFactor_nonneg k
    have one : 0 ≤ rho^k*blockFactor k := mul_nonneg p.le q
    rw [block_succ,pow_succ]
    calc rho^k*rho*(blockFactor k^2*factor (1+rho^k*(rho-2)))
        ≤ rho^k*rho*(blockFactor k^2*(rho^k*(rho-2))) := by gcongr; exact mul_nonneg p.le rho_pos.le
      _ = (rho^k*blockFactor k)^2 := by
        calc _ = (rho^k*blockFactor k)^2*(rho*(rho-2)) := by ring
             _ = _ := by rw [rr,mul_one]
      _ ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ih) (by linarith : 0 ≤ 1+rho^k*blockFactor k)]

def run (X Y : E → E) (w : E) : List ℝ → E
  | [] => w
  | h :: tail => run X Y (w+h • (Y w-X w)) tail

private theorem run_bound (X Y : E → E)
    (refl : ∀ w, ‖w+(2:ℝ) • (Y w-X w)‖ ≤ ‖w‖/2) (w : E) (hs : List ℝ)
    (hn : ∀ h ∈ hs, 0 ≤ h) : ‖run X Y w hs‖ ≤ (hs.map factor).prod*‖w‖ := by
  induction hs generalizing w with
  | nil => simp [run]
  | cons h tl ih =>
    have h₀ : 0 ≤ h := hn _ (by simp)
    have rest : ∀ t ∈ tl, 0 ≤ t := fun t ht => hn t (by simp [ht])
    have fp : 0 ≤ (tl.map factor).prod := listFactor_nonneg tl rest
    have step : ‖w+h • (Y w-X w)‖ ≤ factor h*‖w‖ := by
      have eq : w+h • (Y w-X w) =
          (1-h/2) • w + (h/2) • (w+(2:ℝ) • (Y w-X w)) := by module
      rw [eq]
      calc _ ≤ ‖(1-h/2) • w‖ + ‖(h/2) • (w+(2:ℝ) • (Y w-X w))‖ := norm_add_le _ _
           _ ≤ |1-h/2| * ‖w‖+(h/2)*(‖w‖/2) := by
             rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ h/2)]
             gcongr
             exact refl w
           _ = _ := by unfold factor; ring
    simp only [run,List.map_cons,List.prod_cons]
    calc _ ≤ _ := ih _ rest
         _ ≤ (tl.map factor).prod*(factor h*‖w‖) := mul_le_mul_of_nonneg_left step fp
         _ = _ := by ring

private theorem sector (f : E → ℝ) (df : E → E)
    (strong : ∀ a b, f a+⟪df a,b-a⟫+⟪b-a,b-a⟫/6 ≤ f b)
    (upper : ∀ a b, f b ≤ f a+⟪df a,b-a⟫+3/2*⟪b-a,b-a⟫)
    (center : df 0=0) (x : E) :
    3*(⟪x,x⟫+⟪df x,df x⟫) ≤ 10*⟪x,df x⟫ := by
  let F := fun u : E => f u-⟪u,u⟫/6
  let D := fun u : E => df u-(1/3:ℝ) • u
  have lows : ∀ a b, F a+⟪D a,b-a⟫ ≤ F b := by
    intro a b
    have h := strong a b
    simp only [F,D,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_comm a b] at h ⊢
    linarith only [h]
  have ups : ∀ a b, F b ≤ F a+⟪D a,b-a⟫+(8/3)/2*⟪b-a,b-a⟫ := by
    intro a b
    have h := upper a b
    simp only [F,D,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_comm a b] at h ⊢
    linarith only [h]
  have h := SilverOne.cocoercive_of_models F D (L:=8/3) (by norm_num) lows ups x 0
  simp only [D,center,smul_zero,sub_zero,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x (df x)] at h ⊢
  linarith only [h]

private theorem scaled_shadow (f g : E → ℝ) (df X Y : E → E)
    {L : ℝ} (hL : 0<L) (hsmall : L<2) (hdet : 0 ≤ 7-2*L-L^2)
    (strong : ∀ a b, f a+⟪df a,b-a⟫+⟪b-a,b-a⟫/6 ≤ f b)
    (upper : ∀ a b, f b ≤ f a+⟪df a,b-a⟫+L/2*⟪b-a,b-a⟫)
    (center : df 0=0) (first : ∀ w, w=X w+df (X w))
    (min_g : ∀ w, g 0 ≤ g (Y w))
    (support : ∀ w, g (Y w)-⟪X w-df (X w)-Y w,Y w⟫ ≤ g 0)
    (k : ℕ) (s : ℝ) (sp : 0<s) (scale : s*blockFactor k ≤ 1) (w : E) :
    let v := run X Y w (schedule k)
    4*s^2*(f (Y v)+g (Y v)-(f 0+g 0)) ≤ ‖w‖^2 := by
  have lows : ∀ a b, f a+⟪df a,b-a⟫ ≤ f b := by
    intro a b
    linarith only [strong a b,real_inner_self_nonneg (x:=b-a)]
  have ups : ∀ a b, f b ≤ f a+⟪df a,b-a⟫+3/2*⟪b-a,b-a⟫ := by
    intro a b
    exact (upper a b).trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (by linarith : L/2 ≤ 3/2) real_inner_self_nonneg) _)
  have refl : ∀ u, ‖u+(2:ℝ) • (Y u-X u)‖ ≤ ‖u‖/2 := by
    intro u
    let x:=X u
    let p:=df x
    let y:=Y u
    have eq : u=x+p := first u
    have h₁ := sector f df strong ups center x
    have h₂ : 0 ≤ ⟪x-p-y,y⟫ := by linarith only [min_g u,support u]
    have el : u+(2:ℝ) • (Y u-X u)=(2:ℝ) • y-(x-p) := by
      change u+(2:ℝ) • (y-x)=_
      rw [eq]
      module
    have n₁ : ‖x-p‖^2 ≤ ‖x+p‖^2/4 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      change 3*(⟪x,x⟫+⟪p,p⟫) ≤ 10*⟪x,p⟫ at h₁
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_comm x p] at h₁ ⊢
      linarith only [h₁]
    have n₂ : ‖(2:ℝ) • y-(x-p)‖^2 ≤ ‖x-p‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm x y,real_inner_comm p y] at h₂ ⊢
      linarith only [h₂]
    rw [el,eq]
    nlinarith only [n₁,n₂,norm_nonneg (x+p),norm_nonneg ((2:ℝ) • y-(x-p))]
  let v:=run X Y w (schedule k)
  have dist : s*‖v‖ ≤ ‖w‖ := by
    calc s*‖v‖ ≤ s*(blockFactor k*‖w‖) :=
           mul_le_mul_of_nonneg_left (run_bound X Y refl w _ (schedule_nonneg _)) sp.le
         _ = (s*blockFactor k)*‖w‖ := by ring
         _ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right scale (norm_nonneg w)
         _ = ‖w‖ := one_mul _
  have gap := SilverOne.one_query f df (X v) (Y v) (g (Y v)) (g 0) hL hsmall hdet lows upper center (support v)
  rw [← first v,real_inner_self_eq_norm_sq] at gap
  change 4*s^2*(f (Y v)+g (Y v)-(f 0+g 0)) ≤ ‖w‖^2
  have dsq := mul_self_le_mul_self (mul_nonneg sp.le (norm_nonneg v)) dist
  nlinarith only [dsq, mul_nonneg (sq_nonneg s) (sub_nonneg.mpr gap)]

/-- At N=2^(j+3) the last DRS shadow satisfies the squared silver rate.
X and Y are the actual proximal outputs in centered, normalized coordinates. -/
theorem strongly_convex_shadow (f g : E → ℝ) (df X Y : E → E)
    {L : ℝ} (hL : 0<L) (hsmall : L<2) (hdet : 0 ≤ 7-2*L-L^2)
    (strong : ∀ a b, f a+⟪df a,b-a⟫+⟪b-a,b-a⟫/6 ≤ f b)
    (upper : ∀ a b, f b ≤ f a+⟪df a,b-a⟫+L/2*⟪b-a,b-a⟫)
    (center : df 0=0) (first : ∀ w, w=X w+df (X w))
    (min_g : ∀ w, g 0 ≤ g (Y w))
    (support : ∀ w, g (Y w)-⟪X w-df (X w)-Y w,Y w⟫ ≤ g 0)
    (j : ℕ) (w : E) :
    let v := run X Y w (schedule (j+3))
    4*(rho^(j+3))^2*(f (Y v)+g (Y v)-(f 0+g 0)) ≤ ‖w‖^2 :=
  scaled_shadow f g df X Y hL hsmall hdet strong upper center first min_g support
    (j+3) _ (pow_pos rho_pos _) (silver_factor j) w

private theorem four_factor : rho*blockFactor 2 ≤ 1 := by
  have rr : rho*(rho-2)=1 := by nlinarith only [rho_sq]
  have lo := rho_gt_two
  have hi : rho ≤ 3 := by unfold rho; nlinarith [sqrt_two_sq,Real.sqrt_nonneg 2]
  have hy : 0 ≤ 1-(rho-1)/2 := by linarith
  have hx : 0 ≤ 1-(rho-1)/4 := by linarith
  have h : blockFactor 2 = (1-(rho-1)/4)^2/2 := by
    rw [block_succ 1, block_succ 0,pow_one,rr,pow_zero,one_mul,
      show 1+(rho-2)=rho-1 by ring,show (1:ℝ)+1=2 by norm_num]
    norm_num [blockFactor,schedule,factor,abs_of_nonneg hy]
    ring
  rw [h]
  calc _ ≤ (3:ℝ)*((3/4)^2/2) := by gcongr; linarith
       _ ≤ 1 := by norm_num

/-- The conjectured objective inequality for every nonempty silver schedule, for a
normalized 1/3-strongly convex first term and any closed proper convex second term.
The domain D records where its real-valued representative agrees with the extended
objective. Only supports at proximal outputs and finiteness at the optimum are used. -/
theorem all_silver (f g : E → ℝ) (df X Y : E → E) (D : Set E)
    {L : ℝ} (hL : 0<L) (hsmall : L<2) (hdet : 0 ≤ 7-2*L-L^2)
    (strong : ∀ a b, f a+⟪df a,b-a⟫+⟪b-a,b-a⟫/6 ≤ f b)
    (upper : ∀ a b, f b ≤ f a+⟪df a,b-a⟫+L/2*⟪b-a,b-a⟫)
    (center : df 0=0) (first : ∀ w, w=X w+df (X w))
    (d₀ : (0:E) ∈ D) (dy : ∀ w, Y w ∈ D) (min_g : ∀ w, g 0 ≤ g (Y w))
    (support : ∀ w z, z ∈ D → g (Y w)+⟪X w-df (X w)-Y w,z-Y w⟫ ≤ g z)
    (j : ℕ) (w : E) :
    let k := j+1
    let v := run X Y w (schedule k)
    4*rho^k*(f (Y v)+g (Y v)-(f 0+g 0)) ≤ ‖w‖^2 := by
  have s₀ : ∀ u, g (Y u)-⟪X u-df (X u)-Y u,Y u⟫ ≤ g 0 := by
    intro u
    have h := support u 0 d₀
    rw [zero_sub,inner_neg_right] at h
    exact h
  cases j with
  | zero =>
    let p := df (X w)
    let q := X w-p-Y w
    let v := w+Real.sqrt 2 • (Y w-X w)
    let u := df (X v)
    let t := X v-u-Y v
    have ex (a : E) : SilverTwo.X a (df (X a))=X a := by
      unfold SilverTwo.X
      exact sub_eq_iff_eq_add.mpr (first a)
    have ey (a : E) : SilverTwo.Y a (df (X a)) (X a-df (X a)-Y a)=Y a := by
      unfold SilverTwo.Y
      rw [show a-df (X a)=X a from ex a]
      abel
    have ev : SilverTwo.W w p q = v := by dsimp [SilverTwo.W,v,q]; module
    have up : ∀ a b, f b ≤ f a+⟪df a,b-a⟫+⟪b-a,b-a⟫ := by
      intro a b
      have h := mul_nonneg (show 0 ≤ 1-L/2 by linarith) (real_inner_self_nonneg (x:=b-a))
      linarith only [upper a b,h]
    have low : ∀ a b, f a+⟪df a,b-a⟫ ≤ f b := by
      intro a b
      linarith only [strong a b,real_inner_self_nonneg (x:=b-a)]
    have supp (a z : E) (hz : z ∈ D) : 0 ≤ SilverTwo.supportGap (g z) (g (Y a)) z (Y a)
          (X a-df (X a)-Y a) := by unfold SilverTwo.supportGap; linarith only [support a z hz]
    have tr := SilverTwo.two_queries f g df D w p q u t low up center
      (by rw [ex]) (by rw [ev,ex]) d₀ (by rw [ey]; exact dy w)
      (by rw [ev,ey]; exact dy v)
      (by rw [ey]; exact supp w) (by rw [ev,ey]; exact supp v)
    rw [ev,ey,real_inner_self_eq_norm_sq] at tr
    have hv : run X Y w (schedule 1)=v := by
      simp [schedule,run,v,rho]
      module
    change 4*rho^1*(f (Y (run X Y w (schedule 1)))+g (Y (run X Y w (schedule 1)))-(f 0+g 0)) ≤ _
    rw [hv,pow_one]
    have tc := (le_div_iff₀ (show 0 < 4*(1+Real.sqrt 2) by positivity)).mp tr
    unfold rho
    linarith only [tc]
  | succ j =>
    cases j with
    | zero =>
      exact scaled_shadow f g df X Y hL hsmall hdet strong upper center first min_g s₀
        2 rho rho_pos four_factor w
    | succ j =>
      let k := j+3
      let v := run X Y w (schedule k)
      let s := rho^k
      have hs : 1 ≤ s := one_le_pow₀ (by linarith [rho_gt_two])
      have upperSq := strongly_convex_shadow f g df X Y hL hsmall hdet strong upper center first min_g s₀ j w
      change 4*s^2*(f (Y v)+g (Y v)-(f 0+g 0)) ≤ ‖w‖^2 at upperSq
      change 4*s*(f (Y v)+g (Y v)-(f 0+g 0)) ≤ ‖w‖^2
      by_cases hg : 0 ≤ f (Y v)+g (Y v)-(f 0+g 0)
      · have cmp := mul_nonneg (mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr hs)) hg
        nlinarith only [cmp,upperSq]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge hg)) (sq_nonneg _)

#print axioms all_silver
#print axioms strongly_convex_shadow
end
end SilverContractive
