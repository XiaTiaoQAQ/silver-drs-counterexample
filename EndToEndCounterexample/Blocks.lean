import EndToEndCounterexample.Schedule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! Evaluation of the integer table in overlapping orthogonal coordinate sites. -/
namespace SilverDR.Counterexample
noncomputable section
open scoped RealInnerProductSpace

abbrev Site := EuclideanSpace ℝ (Fin 3)
abbrev Local := Bool → Site
abbrev BlockSpace (m : ℕ) := PiLp 2 (fun _ : Fin (2^m+1) => Site)
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin ((2^m+1)*3))
abbrev Block (m : ℕ) := Fin (2^m)

private def flatEquiv (m : ℕ) : BlockSpace m ≃ₗ[ℝ] Ambient m where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i k := x (finProdFinEquiv (i,k))
  left_inv x := PiLp.ext fun i => PiLp.ext fun k => congrArg
    (fun p : Fin (2^m+1) × Fin 3 => x p.1 p.2) (finProdFinEquiv.symm_apply_apply (i,k))
  right_inv x := PiLp.ext fun i => congrArg (fun j => x j) (finProdFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Flatten adjacent three-coordinate sites in the order of `finProdFinEquiv`. -/
def flatten (m : ℕ) : BlockSpace m ≃ₗᵢ[ℝ] Ambient m :=
  (flatEquiv m).isometryOfInner fun x y => by
    let e : Fin (2^m+1) × Fin 3 ≃ Fin ((2^m+1)*3) := finProdFinEquiv
    calc
      _ = ∑ p : Fin (2^m+1) × Fin 3, ⟪x p.1 p.2,y p.1 p.2⟫ :=
        e.symm.sum_comp (fun p => ⟪x p.1 p.2,y p.1 p.2⟫)
      _ = _ := by rw [Fintype.sum_prod_type]; rfl

def siteMap {m : ℕ} (i : Fin (2^m+1)) : Site →ₗ[ℝ] BlockSpace m :=
  ((WithLp.linearEquiv 2 ℝ (Fin (2^m+1) → Site)).symm.toLinearMap).comp
    (LinearMap.single ℝ (fun _ => Site) i)

private theorem site_inner {m : ℕ} (i k : Fin (2^m+1)) (a b : Site) :
    ⟪siteMap i a,siteMap k b⟫ = if i = k then ⟪a,b⟫ else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_eq_single i]
  · change ⟪Pi.single (f := fun _ => Site) i a i, Pi.single (f := fun _ => Site) k b i⟫ = _
    rw [Pi.single_eq_same]
    split
    · subst k; rw [Pi.single_eq_same]
    · rename_i h; rw [Pi.single_eq_of_ne h, inner_zero_right]
  · intro l hl
    change ⟪Pi.single (f := fun _ => Site) i a l, Pi.single (f := fun _ => Site) k b l⟫ = 0
    rw [Pi.single_eq_of_ne hl, inner_zero_left]

def embed {m : ℕ} (j : Block m) : Local →ₗ[ℝ] Ambient m :=
  (flatten m).toLinearEquiv.toLinearMap.comp
    ((siteMap j.castSucc).comp (LinearMap.proj false) +
     (siteMap j.succ).comp (LinearMap.proj true))

theorem embed_apply {m : ℕ} (j : Block m) (u : Local) :
    embed j u = flatten m (siteMap j.castSucc (u false) + siteMap j.succ (u true)) := rfl

theorem embed_inner {m : ℕ} (j k : Block m) (u v : Local) :
    ⟪embed j u, embed k v⟫ =
      (if j.val = k.val then ⟪u false,v false⟫ else 0) +
      (if j.val = k.val+1 then ⟪u false,v true⟫ else 0) +
      (if j.val+1 = k.val then ⟪u true,v false⟫ else 0) +
      (if j.val = k.val then ⟪u true,v true⟫ else 0) := by
  simp only [embed_apply, LinearIsometryEquiv.inner_map_map, inner_add_left, inner_add_right,
    site_inner, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ, Nat.add_right_cancel_iff]
  ring

def coordinate (v : Pair) (b : Bool) (k : Fin 3) : K :=
  (if b then v.right else v.left)[k.val]!

def readVec (v : Vec) : Site := fun i => value v[i.val]!
def readPair (v : Pair) : Local := fun b => if b then readVec v.right else readVec v.left

theorem read_coordinate (v : Pair) (b : Bool) (k : Fin 3) :
    (readPair v b) k = value (coordinate v b k) := by cases b <;> rfl

theorem read_dot {v u : Vec} (hv : v.length = 3) (hu : u.length = 3) :
    ⟪readVec v,readVec u⟫ = value (dot v u) := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hv
  obtain ⟨e,f,g,rfl⟩ := List.length_eq_three.mp hu
  simp [PiLp.inner_apply, Fin.sum_univ_three, readVec, dot, value_plus, value_times,
    show value (integer 0) = 0 by simp [integer,value], real_inner_comm, mul_comm]

def Shape (u : Pair) : Prop := u.left.length = 3 ∧ u.right.length = 3
instance (u : Pair) : Decidable (Shape u) := inferInstanceAs (Decidable (_ ∧ _))

theorem embed_same {m : ℕ} (j : Block m) {u v : Pair} (hu : Shape u) (hv : Shape v) :
    ⟪embed j (readPair u),embed j (readPair v)⟫ = value (pdot u v) := by
  rw [embed_inner]
  simp only [if_pos rfl, Nat.ne_of_lt (Nat.lt_succ_self _), Nat.succ_ne_self, if_false,
    add_zero, readPair, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pdot, value_plus,
    read_dot hu.1 hv.1,read_dot hu.2 hv.2]

theorem embed_forward {m : ℕ} {j k : Block m} (h : j.val+1 = k.val)
    {u v : Pair} (hu : Shape u) (hv : Shape v) :
    ⟪embed j (readPair u),embed k (readPair v)⟫ = value (dot u.right v.left) := by
  rw [embed_inner,if_neg (show j.val ≠ k.val by omega),if_neg (show j.val ≠ k.val+1 by omega),if_pos h]
  simpa only [if_neg (show j.val ≠ k.val by omega),zero_add,add_zero] using read_dot hu.2 hv.1

theorem embed_backward {m : ℕ} {j k : Block m} (h : k.val+1 = j.val)
    {u v : Pair} (hu : Shape u) (hv : Shape v) :
    ⟪embed j (readPair u),embed k (readPair v)⟫ = value (dot u.left v.right) := by
  rw [embed_inner,if_neg (show j.val ≠ k.val by omega),if_pos h.symm,if_neg (show j.val+1 ≠ k.val by omega)]
  simpa only [if_neg (show j.val ≠ k.val by omega),zero_add,add_zero] using read_dot hu.1 hv.2

/-- Scale of a raw integer coordinate, including the common table denominator B. -/
def factor {m : ℕ} (j : Block m) : ℝ := blockScale m j / (B:ℝ)
def place {m : ℕ} (j : Block m) : Local →ₗ[ℝ] Ambient m := factor j • embed j

theorem place_apply {m : ℕ} (j : Block m) (u : Local) :
    place j u = factor j • embed j u := rfl

theorem factor_next {m : ℕ} {j k : Block m} (h : j.val+1 = k.val) :
    factor k = factor j * eta (level m j) := by
  have hk := k.isLt
  rw [factor,factor,← h,scale_next _ _ (by omega)]
  ring

end
end SilverDR.Counterexample
