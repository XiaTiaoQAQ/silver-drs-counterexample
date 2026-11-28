import Counterexample
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Global regularity of the Moreau envelope, including its entire subgradient graph. -/
namespace SilverDR.Counterexample
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A pointwise global affine minorant at every point implies Jensen's inequality. -/
theorem convex_of_supports (F : E → ℝ) (p : E → E)
    (support : ∀ x y, F x + ⟪p x, y-x⟫ ≤ F y) : ConvexOn ℝ univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let z := a • x + b • y
  have hz : a * ⟪p z, x-z⟫ + b * ⟪p z, y-z⟫ = 0 := by
    simp only [inner_sub_right]
    rw [show ⟪p z,z⟫ = a*⟪p z,x⟫ + b*⟪p z,y⟫ by
      simp [z, inner_add_right, real_inner_smul_right]]
    linear_combination -(a*⟪p z,x⟫ + b*⟪p z,y⟫) * hab
  change F z ≤ a * F x + b * F y
  nlinarith only [hz, mul_le_mul_of_nonneg_left (support z x) ha,
    mul_le_mul_of_nonneg_left (support z y) hb, congrArg (· * F z) hab]

private theorem exists_prox_center (c : ℝ) (hpos : 0 < c) (φ : E → ℝ) (hc : Continuous φ)
    (hn : ∀ z, 0 ≤ φ z) (x : E) :
    ∃ z, ∀ v, φ z + c*⟪x-z,x-z⟫ ≤ φ v + c*⟪x-v,x-v⟫ := by
  let F := fun z : E => φ z + c*⟪x-z,x-z⟫
  let R := φ x / c + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (hn x) hpos.le]
  have cont : Continuous F := hc.add (continuous_const.mul
    ((continuous_const.sub continuous_id).inner (continuous_const.sub continuous_id)))
  have hx : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self (by linarith)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  refine ⟨z, fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall x R
  · exact hz hv
  · apply le_trans (hz hx)
    change φ x + c*⟪x-x,x-x⟫ ≤ φ v + c*⟪x-v,x-v⟫
    rw [sub_self,inner_zero_left,mul_zero,add_zero,real_inner_self_eq_norm_sq]
    rw [Metric.mem_closedBall, dist_comm v x, dist_eq_norm] at hv
    have hd : R < ‖x-v‖ := lt_of_not_ge hv
    have hφ : φ x / c < ‖x-v‖ := by dsimp [R] at hd; linarith
    have hsq : ‖x-v‖ ≤ ‖x-v‖^2 := by nlinarith [sq_nonneg (‖x-v‖-1)]
    linarith only [(div_lt_iff₀ hpos).mp hφ, mul_le_mul_of_nonneg_left hsq hpos.le, hn v]

omit [FiniteDimensional ℝ E] in
/-- At a quadratic minimizer the residual supports the original convex function.
The one-sided limit is along the segment from the minimizer to any test point. -/
private theorem center_support (L : ℝ) (φ : E → ℝ) (hc : ConvexOn ℝ univ φ) (x z : E)
    (hz : ∀ v, φ z + (L/2)*⟪x-z,x-z⟫ ≤ φ v + (L/2)*⟪x-v,x-v⟫)
    (v : E) : φ z + ⟪L • (x-z),v-z⟫ ≤ φ v := by
  have bound (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      φ z + L*⟪x-z,v-z⟫ - φ v ≤ t*((L/2)*⟪v-z,v-z⟫) := by
    have hconv := hc.2 (mem_univ z) (mem_univ v) (show 0 ≤ 1-t by linarith) ht.le (by ring)
    have heq : x-((1-t) • z + t • v) = (x-z)-t • (v-z) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hmin := hz ((1-t) • z + t • v)
    rw [heq] at hmin
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm] at hmin ⊢
    simp only [smul_eq_mul] at hconv
    apply le_of_mul_le_mul_left (a := t) _ ht
    linarith only [hmin, hconv]
  have hlim : Tendsto (fun t : ℝ => t*((L/2)*⟪v-z,v-z⟫)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const ((L/2)*⟪v-z,v-z⟫)
  have h := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht ht' using bound t ht ht')
  rw [real_inner_smul_left]
  linarith

omit [FiniteDimensional ℝ E] in
private theorem unit_penalty (w z : E) : (1/2:ℝ)*⟪w-z,w-z⟫ = ⟪z-w,z-w⟫/2 := by
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sub_rev w z]
  ring

omit [FiniteDimensional ℝ E] in
/-- The unrestricted unit-prox minimum is exactly membership in (I + ∂F)⁻¹. -/
theorem unit_prox_iff_support (F : E → ℝ) (hv : ConvexOn ℝ univ F) (w x : E) :
    IsUnitProx F w x ↔ ∀ z, F x + ⟪w-x,z-x⟫ ≤ F z := by
  constructor
  · intro hx
    simpa only [one_smul] using center_support 1 F hv w x
      (fun z => by simpa only [unit_penalty] using hx z)
  · exact prox_at_support F w x (w-x) rfl

theorem exists_unique_unit_prox (F : E → ℝ) (hc : Continuous F) (hv : ConvexOn ℝ univ F)
    (hn : ∀ x, 0 ≤ F x) (w : E) : ∃! x, IsUnitProx F w x := by
  obtain ⟨x,hx⟩ := exists_prox_center (1/2) (by norm_num) F hc hn w
  have px : IsUnitProx F w x := fun z => by simpa only [unit_penalty] using hx z
  refine ⟨x,px,fun y py => ?_⟩
  have h₁ := (unit_prox_iff_support F hv w x).mp px y
  have h₂ := (unit_prox_iff_support F hv w y).mp py x
  have h : ⟪y-x,y-x⟫ ≤ 0 := by
    simp only [inner_sub_left,inner_sub_right,real_inner_comm] at h₁ h₂ ⊢
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h (real_inner_self_nonneg)))

/-- The envelope has a globally cocoercive Fréchet gradient. The last field identifies
every supporting slope, as in the subdifferential definition of smoothness. -/
theorem moreau_regular (φ : E → ℝ) (hc : Continuous φ) (hv : ConvexOn ℝ univ φ)
    (hn : ∀ z, 0 ≤ φ z) (h0 : φ 0 = 0) :
    let f := envelope (9/5) φ
    ∃ p : E → E, ConvexOn ℝ univ f ∧ (∀ x, HasGradientAt f (p x) x) ∧
      (∀ x y, (5/9:ℝ)*‖p x-p y‖^2 ≤ ⟪p x-p y,x-y⟫) ∧ LipschitzWith (9/5) p ∧
      f 0 = 0 ∧ p 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧
      ∀ x s, (∀ y, f x + ⟪s,y-x⟫ ≤ f y) ↔ s = p x := by
  let f := envelope (9/5) φ
  choose z hz using exists_prox_center (9/10) (by norm_num) φ hc hn
  let p := fun x => (9/5:ℝ) • (x-z x)
  have hs (x y : E) := center_support (9/5) φ hv x (z x)
    (by simpa only [show (9/5/2:ℝ) = 9/10 by norm_num] using hz x) y
  have models (x : E) := envelope_at_support (9/5) (by norm_num) φ hn (z x) x (p x)
    rfl (hs x)
  have lower (x y : E) : f x + ⟪p x,y-x⟫ ≤ f y := (models x).2 y
  have upper (x y : E) : f y ≤ f x + ⟪p x,y-x⟫ + (9/10:ℝ)*⟪y-x,y-x⟫ := by
    have h := hz y (z x)
    change envelope _ _ _ ≤ envelope _ _ _ + _ + _
    rw [(models x).1, (models y).1]
    simp only [p, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, real_inner_comm] at h ⊢
    linarith only [h]
  have grad (x : E) : HasGradientAt f (p x) x := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_norm_pow_id (E' := E)
      (show 1 < 2 by decide))
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with h
    have lo := lower x (x+h)
    have hi := upper x (x+h)
    simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq] at lo hi
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [lo]), one_mul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    linarith [sq_nonneg ‖h‖]
  have coco (x y : E) : (5/9:ℝ)*‖p x-p y‖^2 ≤ ⟪p x-p y,x-y⟫ := by
    have mono : 0 ≤ ⟪p x-p y,z x-z y⟫ := by
      have hx := hs x (z y)
      have hy := hs y (z x)
      change φ (z x) + ⟪p x,_⟫ ≤ _ at hx
      change φ (z y) + ⟪p y,_⟫ ≤ _ at hy
      simp only [inner_sub_left, inner_sub_right] at hx hy ⊢
      linarith
    have eq (t : E) : (5/9:ℝ) • p t = t-z t := by simp [p, smul_smul]
    have he : x-y = (z x-z y) + (5/9:ℝ) • (p x-p y) := by rw [smul_sub,eq,eq]; abel
    rw [he, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have lip : LipschitzWith (9/5) p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat]
    have h := (coco x y).trans (real_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg (p x-p y)) with he | he
    · rw [← he]; positivity
    · apply le_of_mul_le_mul_left (a := ‖p x-p y‖) _ he
      linarith only [h]
  have origin := envelope_at_support (9/5) (by norm_num) φ hn 0 0 0 (by simp)
    (fun v => by simpa [h0] using hn v)
  have f0 : f 0 = 0 := by simpa [f,h0] using origin.1
  have fnon (x : E) : 0 ≤ f x := by
    have h : f 0 + ⟪(0:E), x-0⟫ ≤ f x := origin.2 x
    simpa [f0] using h
  have graph (x s : E) : (∀ y, f x + ⟪s,y-x⟫ ≤ f y) ↔ s = p x := by
    constructor
    · intro h
      let d := s - p x
      have hi := (h (x + (5/9:ℝ) • d)).trans (upper x (x + (5/9:ℝ) • d))
      have hd : ⟪d,d⟫ = ⟪s,d⟫ - ⟪p x,d⟫ := inner_sub_left _ _ _
      simp only [add_sub_cancel_left,real_inner_smul_left,real_inner_smul_right] at hi
      have hzero : ‖d‖^2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        linarith only [hi, hd, real_inner_self_nonneg (x := d)]
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hzero))
    · rintro rfl
      exact lower x
  refine ⟨p, convex_of_supports f p lower, grad, coco, lip, f0, ?_, fnon, graph⟩
  exact ((graph 0 0).mp (fun y => by simpa [f0] using fnon y)).symm

end
end SilverDR.Counterexample
