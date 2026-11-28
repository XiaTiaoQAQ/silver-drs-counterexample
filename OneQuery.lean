import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sharp range of smoothness for the first DRS shadow at unit proximal parameter. -/
namespace SilverOne
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def gap (L a b : ℝ) (x y p q : E) :=
  2*L*(a-b-⟪q,x-y⟫) - ⟪p-q,p-q⟫

private theorem interpolation (f : E → ℝ) (df : E → E) {L : ℝ} (hL : 0 < L)
    (lower : ∀ a b, f a + ⟪df a,b-a⟫ ≤ f b)
    (upper : ∀ a b, f b ≤ f a + ⟪df a,b-a⟫ + L/2*⟪b-a,b-a⟫) (x y : E) :
    0 ≤ gap L (f x) (f y) x y (df x) (df y) := by
  let z := x - (1/L) • (df x-df y)
  have h := le_trans (lower y z) (upper x z)
  have id : (f x + ⟪df x,z-x⟫ + L/2*⟪z-x,z-x⟫ - (f y+⟪df y,z-y⟫))*(2*L)
      = gap L (f x) (f y) x y (df x) (df y) := by
    simp only [z, gap, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (df x) (df y)]
    field_simp [hL.ne']
    ring
  rw [← id]
  exact mul_nonneg (sub_nonneg.mpr h) (by positivity)

theorem cocoercive_of_models (f : E → ℝ) (df : E → E) {L : ℝ} (hL : 0 < L)
    (lower : ∀ a b, f a + ⟪df a,b-a⟫ ≤ f b)
    (upper : ∀ a b, f b ≤ f a + ⟪df a,b-a⟫ + L/2*⟪b-a,b-a⟫) (x y : E) :
    ⟪df x-df y,df x-df y⟫ ≤ L*⟪df x-df y,x-y⟫ := by
  have h₁ := interpolation f df hL lower upper x y
  have h₂ := interpolation f df hL lower upper y x
  simp only [gap, inner_sub_left, inner_sub_right, real_inner_comm (df x) (df y)]
    at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- The first pair of proximal evaluations. The optimum is centered at zero,
the input is x+p, and x-p-y is a subgradient of g at the second shadow y.
Only the supporting inequality at the optimum is needed from g, including
when its effective domain is a proper subset of the space. -/
theorem one_query (f : E → ℝ) (df : E → E) (x y : E) (gy g₀ : ℝ)
    {L : ℝ} (hL : 0 < L) (hsmall : L < 2) (hdet : 0 ≤ 7-2*L-L^2)
    (lower : ∀ a b, f a + ⟪df a,b-a⟫ ≤ f b)
    (upper : ∀ a b, f b ≤ f a + ⟪df a,b-a⟫ + L/2*⟪b-a,b-a⟫)
    (center : df 0 = 0) (support : gy-⟪x-df x-y,y⟫ ≤ g₀) :
    f y + gy - (f 0+g₀) ≤ ⟪x+df x,x+df x⟫/4 := by
  let p := df x
  let t := df y
  have i₁ := interpolation f df hL lower upper 0 y
  have i₂ := interpolation f df hL lower upper x y
  have i₃ := interpolation f df hL lower upper 0 x
  have i₄ := interpolation f df hL lower upper x 0
  rw [center] at i₁ i₃ i₄
  have htwo : 0 < 2-L := sub_pos.mpr hsmall
  let u := (2:ℝ) • y-x+p-t
  let v := (2-L) • t+(L-1) • p
  have hg : 0 ≤ g₀-gy+⟪x-p-y,y⟫ := by dsimp [p]; linarith
  have energy : 0 ≤ (2-L) * (4*L*(g₀-gy+⟪x-p-y,y⟫)
      + gap L (f 0) (f y) 0 y 0 t + gap L (f x) (f y) x y p t
      + 2*gap L (f 0) (f x) 0 x 0 p + gap L (f x) (f 0) x 0 p 0
      + L*⟪u,u⟫) + ⟪v,v⟫ + (7-2*L-L^2)*⟪p,p⟫ := by
    have hu := real_inner_self_nonneg (x := u)
    have hv := real_inner_self_nonneg (x := v)
    have hp := real_inner_self_nonneg (x := p)
    change 0 ≤ gap L (f 0) (f y) 0 y 0 t at i₁
    change 0 ≤ gap L (f x) (f y) x y p t at i₂
    change 0 ≤ gap L (f 0) (f x) 0 x 0 p at i₃
    change 0 ≤ gap L (f x) (f 0) x 0 p 0 at i₄
    positivity
  have identity : (2-L) * (4*L*(g₀-gy+⟪x-p-y,y⟫)
      + gap L (f 0) (f y) 0 y 0 t + gap L (f x) (f y) x y p t
      + 2*gap L (f 0) (f x) 0 x 0 p + gap L (f x) (f 0) x 0 p 0
      + L*⟪u,u⟫) + ⟪v,v⟫ + (7-2*L-L^2)*⟪p,p⟫
      = (4*L*(2-L))*(⟪x+p,x+p⟫/4 - (f y+gy-(f 0+g₀))) := by
    simp only [gap, u, v, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_zero_left, inner_zero_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x y, real_inner_comm x p,
      real_inner_comm x t, real_inner_comm y p, real_inner_comm y t, real_inner_comm p t]
    ring
  rw [identity] at energy
  have hfac : 0 < 4*L*(2-L) := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right energy hfac)

/-- The full endpoint satisfies the two scalar conditions of one_query. -/
theorem endpoint : 0 < 2*Real.sqrt 2-1 ∧ 2*Real.sqrt 2-1 < 2 ∧
    0 ≤ 7-2*(2*Real.sqrt 2-1)-(2*Real.sqrt 2-1)^2 := by
  have sq : Real.sqrt 2 ^2=2 := Real.sq_sqrt (by norm_num)
  have h := Real.sqrt_nonneg 2
  constructor
  · nlinarith
  constructor <;> nlinarith

#print axioms one_query
/-- Objective on the two-dimensional line-projection example in the note.
The normalized squared overlap of the line with the quadratic direction is b. -/
theorem line_witness {L : ℝ} (hL : 0 < L) :
    let b := (1+L)^2/(8*L)
    L*b/2*(1-4*L*b/(1+L)^2) = (1+L)^2/32 := by
  dsimp only
  have d : 0 < 1+L := by positivity
  field_simp [hL.ne', d.ne']
  ring

theorem line_witness_exceeds {L : ℝ} (hL : 2*Real.sqrt 2-1 < L) :
    (1:ℝ)/4 < (1+L)^2/32 := by
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have root := Real.sqrt_nonneg 2
  have b : 0 < 1+L+2*Real.sqrt 2 := by linarith
  nlinarith only [sq, mul_pos (sub_pos.mpr hL) b]

#print axioms endpoint
#print axioms line_witness
#print axioms line_witness_exceeds
end
end SilverOne
