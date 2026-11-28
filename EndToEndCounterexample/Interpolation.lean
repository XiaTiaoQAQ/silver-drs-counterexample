import EndToEndCounterexample.Blocks
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Convex.Function

/-! Global finite max-affine interpolants from the certified integer rows. -/
namespace SilverDR.Counterexample
noncomputable section
open scoped RealInnerProductSpace
open Set

def rowAt (rows : List Row) (i : Fin rows.length) : Row := rows[i.val]!
def height (u : Row) := value u.h / 100000
def cost (u : Row) := value u.c / 100000

structure ValidTable (rows : List Row) : Prop where
  localOK : allOK rows = true
  tail : tailOK rows = true
  data : ∀ i : Fin rows.length, let u := rowAt rows i
    Shape u.x ∧ Shape u.p ∧ u.c = minus (scale heightScale (pdot u.p u.x)) u.h

set_option maxRecDepth 10000 in
theorem first_valid : ValidTable first := ⟨first_supports,tail_conditions.1,by decide⟩

set_option maxRecDepth 10000 in
theorem second_valid : ValidTable second := ⟨second_supports,tail_conditions.2.1,by decide⟩

private theorem member_row {rows : List Row} (i : Fin rows.length) : rowAt rows i ∈ rows := by
  simpa only [rowAt,getElem!_pos rows i.val i.isLt] using List.getElem_mem i.isLt

private theorem row_bounds {rows : List Row} (ok : ValidTable rows) (i j : Fin rows.length)
    (ell : ℕ) :
    let u := rowAt rows i
    let v := rowAt rows j
    0 ≤ height v ∧ 0 ≤ cost u ∧
      value (pdot u.p v.x) ≤ cost u + height v ∧
      0 ≤ cost u + eta ell ^ 2 * height v - eta ell * value (dot u.p.right v.x.left) ∧
      0 ≤ eta ell ^ 2 * cost u + height v - eta ell * value (dot u.p.left v.x.right) := by
  let u := rowAt rows i
  let v := rowAt rows j
  change 0 ≤ height v ∧ 0 ≤ cost u ∧ _ ∧ _ ∧ _
  have cert (k : ℕ) (hk : k < 9) := local_support_values rows ok.localOK i.isLt j.isLt hk
  have h := cert 0 (by decide)
  have hh : 0 < value v.h := (local_support_values rows ok.localOK j.isLt j.isLt (by decide : 0 < 9)).1
  have hc : 0 < value u.c := h.2.1
  have hsame : 0 ≤ value (same u v) := h.2.2.1
  rw [same,value_minus,value_plus,value_scale] at hsame
  have hscale : (heightScale : ℝ) = 100000 := by norm_num [heightScale]
  have hden : (bridgeDen : ℝ) = 176 := by norm_num [bridgeDen]
  rw [hscale] at hsame
  change 0 ≤ value v.h / 100000 ∧ 0 ≤ value u.c / 100000 ∧
    value (pdot u.p v.x) ≤ value u.c / 100000 + value v.h / 100000 ∧ _ ∧ _
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  by_cases he : ell < 9
  · have hf : 0 < value (forward u v (bridge ell)) := (cert ell he).2.2.2.1
    have hb : 0 < value (backward u v (bridge ell)) := (cert ell he).2.2.2.2
    simp only [forward,backward,value_minus,value_plus,value_scale,value_times,Int.cast_pow,
      Int.cast_mul,hden,hscale] at hf hb
    change 0 ≤ cost u + eta ell ^ 2 * height v - eta ell * _ ∧
      0 ≤ eta ell ^ 2 * cost u + height v - eta ell * _
    dsimp only [cost,height,eta]
    constructor <;> linarith only [hf,hb]
  · have t := List.all_eq_true.mp ok.tail u (member_row i)
    have t' := List.all_eq_true.mp t v (member_row j)
    simp only [Bool.and_eq_true] at t'
    obtain ⟨hf,hb⟩ := t'
    have hf' := lowerPos_sound _ hf
    have hb' := lowerPos_sound _ hb
    simp only [value_minus,value_times,value_scale,Int.cast_mul,hden,hscale] at hf' hb'
    have hm := eta_mono (show 9 ≤ ell by omega)
    have ef : value (dot u.p.right v.x.left) ≤ eta ell * height v := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hm (by exact div_nonneg hh.le (by norm_num)))
      dsimp [eta,height]; linarith only [hf']
    have eb : value (dot u.p.left v.x.right) ≤ eta ell * cost u := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hm (by exact div_nonneg hc.le (by norm_num)))
      dsimp [eta,cost]; linarith only [hb']
    change 0 ≤ cost u + eta ell ^ 2 * height v - eta ell * _ ∧
      0 ≤ eta ell ^ 2 * cost u + height v - eta ell * _
    have f := mul_le_mul_of_nonneg_left ef (eta_pos ell).le
    have b := mul_le_mul_of_nonneg_left eb (eta_pos ell).le
    have ch : 0 ≤ cost u := div_nonneg hc.le (by norm_num)
    have vh : 0 ≤ height v := div_nonneg hh.le (by norm_num)
    constructor <;> linarith only [f,b,ch,vh]

/-- Every ordered pair of rows, including rows belonging to distant blocks. -/
theorem placed_support {rows : List Row} (ok : ValidTable rows) {m : ℕ} (j k : Block m)
    (i t : Fin rows.length) :
    let u := rowAt rows i
    let v := rowAt rows t
    ⟪place j (readPair u.p),place k (readPair v.x)⟫ - factor j ^ 2 * cost u ≤
      factor k ^ 2 * height v := by
  let u := rowAt rows i
  let v := rowAt rows t
  change ⟪place j (readPair u.p),place k (readPair v.x)⟫ - _ ≤ _
  rw [place_apply,place_apply,real_inner_smul_left,real_inner_smul_right]
  have hu : Shape u.p := (ok.data i).2.1
  have hv : Shape v.x := (ok.data t).1
  have h := row_bounds ok i t 0
  by_cases eq : j = k
  · subst k
    rw [embed_same j hu hv]
    have s : value (pdot u.p v.x) ≤ cost u + height v := h.2.2.1
    change _ - factor j ^ 2 * cost u ≤ factor j ^ 2 * height v
    linarith only [mul_le_mul_of_nonneg_left s (sq_nonneg (factor j))]
  · by_cases hf : j.val+1 = k.val
    · rw [embed_forward hf hu hv,factor_next hf]
      have hf' := (row_bounds ok i t (level m j)).2.2.2.1
      simpa only [← mul_assoc] using
        scaled_forward (factor j) (eta (level m j)) (cost u) (height v) _ hf'
    · by_cases hb : k.val+1 = j.val
      · rw [embed_backward hb hu hv,factor_next hb]
        have hb' := (row_bounds ok i t (level m k)).2.2.2.2
        simpa only [← mul_assoc] using
          scaled_backward (factor k) (eta (level m k)) (cost u) (height v) _ hb'
      · rw [embed_inner]
        simp only [if_neg (show j.val ≠ k.val by exact fun he => eq (Fin.ext he)),
          if_neg (Ne.symm hb),if_neg hf,add_zero,mul_zero,zero_sub]
        exact le_trans (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) h.2.1))
          (mul_nonneg (sq_nonneg _) h.1)

abbrev PlaneIndex (m : ℕ) (rows : List Row) := Option (Block m × Fin rows.length)

def slope (m : ℕ) (rows : List Row) : PlaneIndex m rows → Ambient m
  | none => 0
  | some (j,i) => place j (readPair (rowAt rows i).p)

def interceptCost (m : ℕ) (rows : List Row) : PlaneIndex m rows → ℝ
  | none => 0
  | some (j,i) => factor j ^ 2 * cost (rowAt rows i)

/-- A maximum over both the tabulated planes and the constant zero plane. -/
def tableMax (m : ℕ) (rows : List Row) (x : Ambient m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪slope m rows i,x⟫ - interceptCost m rows i)

theorem plane_le (m : ℕ) (rows : List Row) (i : PlaneIndex m rows) (x : Ambient m) :
    ⟪slope m rows i,x⟫ - interceptCost m rows i ≤ tableMax m rows x :=
  Finset.le_sup' (fun i => ⟪slope m rows i,x⟫ - interceptCost m rows i) (Finset.mem_univ i)

theorem table_nonneg (m : ℕ) (rows : List Row) (x : Ambient m) : 0 ≤ tableMax m rows x := by
  simpa only [slope,interceptCost,inner_zero_left,sub_zero] using plane_le m rows none x

theorem table_zero (m : ℕ) {rows : List Row} (ok : ValidTable rows) : tableMax m rows 0 = 0 := by
  apply le_antisymm _ (table_nonneg _ _ _)
  apply Finset.sup'_le
  rintro (_ | ⟨j,i⟩) _
  · simp [slope,interceptCost]
  · simp only [inner_zero_right,zero_sub,interceptCost,neg_nonpos]
    exact mul_nonneg (sq_nonneg _) (row_bounds ok i i 0).2.1

theorem table_continuous (m : ℕ) (rows : List Row) : Continuous (tableMax m rows) :=
  Continuous.finset_sup'_apply _ fun _ _ =>
    (continuous_const.inner continuous_id).sub continuous_const

theorem table_convex (m : ℕ) (rows : List Row) : ConvexOn ℝ univ (tableMax m rows) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  apply Finset.sup'_le
  intro i _
  have h := mul_le_mul_of_nonneg_left (plane_le m rows i x) ha
  have h' := mul_le_mul_of_nonneg_left (plane_le m rows i y) hb
  simp only [inner_add_right,real_inner_smul_right,smul_eq_mul]
  linarith only [h,h',congrArg (· * interceptCost m rows i) hab]

theorem sample {m : ℕ} {rows : List Row} (ok : ValidTable rows) (j : Block m) (i : Fin rows.length) :
    let u := rowAt rows i
    let x := place j (readPair u.x)
    let p := place j (readPair u.p)
    tableMax m rows x = factor j ^ 2 * height u ∧
      ∀ y, tableMax m rows x + ⟪p,y-x⟫ ≤ tableMax m rows y := by
  let u := rowAt rows i
  let x := place j (readPair u.x)
  let p := place j (readPair u.p)
  change tableMax m rows x = factor j ^ 2 * height u ∧ ∀ y, tableMax m rows x + ⟪p,y-x⟫ ≤ _
  have hcost : value u.c = 100000 * value (pdot u.p u.x) - value u.h := by
    have h := congrArg value (ok.data i).2.2
    simpa only [value_minus,value_scale,show (heightScale:ℝ) = 100000 by norm_num [heightScale]] using h
  have eq : ⟪p,x⟫ - factor j ^ 2 * cost u = factor j ^ 2 * height u := by
    dsimp only [p,x]
    rw [place_apply,place_apply,real_inner_smul_left,real_inner_smul_right,
      embed_same j (ok.data i).2.1 (ok.data i).1]
    dsimp only [cost,height]
    rw [hcost]; ring
  have val : tableMax m rows x = factor j ^ 2 * height u := by
    apply le_antisymm _ (eq ▸ plane_le m rows (some (j,i)) x)
    apply Finset.sup'_le
    rintro (_ | ⟨k,t⟩) _
    · simp only [slope,inner_zero_left,interceptCost,sub_zero]
      exact mul_nonneg (sq_nonneg _) (row_bounds ok i i 0).1
    · exact placed_support ok k j t i
  refine ⟨val, fun y => ?_⟩
  have h : ⟪p,y⟫ - factor j ^ 2 * cost u ≤ _ := plane_le m rows (some (j,i)) y
  rw [val,← eq,inner_sub_right]
  linarith

end
end SilverDR.Counterexample
