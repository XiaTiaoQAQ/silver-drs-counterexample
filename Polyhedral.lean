import OneQuery
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite max-affine interpolation used in the polyhedral reduction of the DRS problem. -/
namespace SilverDR.Polyhedral
open scoped RealInnerProductSpace
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def planes (S : Finset I) (hs : S.Nonempty) (x p : I → E) (v : I → ℝ) (z : E) : ℝ :=
  S.sup' hs (fun i => v i + ⟪p i, z - x i⟫)

/-- The maximum of the supporting planes reproduces the specified values. -/
theorem plane_value (S : Finset I) (hs : S.Nonempty) (x p : I → E) (v : I → ℝ)
    (model : ∀ i ∈ S, ∀ j ∈ S, v i + ⟪p i, x j-x i⟫ ≤ v j) {j : I} (hj : j ∈ S) :
    planes S hs x p v (x j) = v j := by
  apply le_antisymm
  · exact Finset.sup'_le hs _ (fun i hi => model i hi j hj)
  · have h := Finset.le_sup' (fun i => v i + ⟪p i, x j-x i⟫) hj
    simpa [planes] using h

/-- Translating samples by minus the gradient over L turns smooth interpolation
    into ordinary support inequalities for the unsmoothed polyhedral function. -/
theorem shifted_support (r : ℝ) (xi xj pi pj : E) (fi fj : ℝ)
    (h : fi + ⟪pi,xj-xi⟫ + r/2*⟪pj-pi,pj-pi⟫ ≤ fj) :
    fi-r/2*⟪pi,pi⟫ + ⟪pi,(xj-r • pj)-(xi-r • pi)⟫ ≤ fj-r/2*⟪pj,pj⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm pj pi] at h ⊢
  linarith

/-- At each input the indicated shifted sample attains the exact Moreau-envelope
value. The second assertion is the global minimization inequality over all z. -/
theorem finite_moreau (S : Finset I) (hs : S.Nonempty) (x p : I → E) (f : I → ℝ)
    {r : ℝ} (hr : 0 < r)
    (model : ∀ i ∈ S, ∀ j ∈ S, f i + ⟪p i, x j-x i⟫ +
      r/2*⟪p j-p i,p j-p i⟫ ≤ f j) {j : I} (hj : j ∈ S) :
    let u := fun i => x i-r • p i
    let v := fun i => f i-r/2*⟪p i,p i⟫
    let phi := planes S hs u p v
    phi (u j) + ⟪u j-x j,u j-x j⟫/(2*r) = f j ∧
      ∀ z, f j + ⟪z-u j,z-u j⟫/(2*r) ≤ phi z + ⟪z-x j,z-x j⟫/(2*r) := by
  dsimp only
  let u := fun i => x i-r • p i
  let v := fun i => f i-r/2*⟪p i,p i⟫
  change planes S hs u p v (u j) + ⟪u j-x j,u j-x j⟫/(2*r) = f j ∧
    ∀ z, f j + ⟪z-u j,z-u j⟫/(2*r) ≤ planes S hs u p v z + ⟪z-x j,z-x j⟫/(2*r)
  have hu := plane_value S hs u p v
    (fun i hi l hl => shifted_support r _ _ _ _ _ _ (model i hi l hl)) hj
  constructor
  · rw [hu]
    simp only [u, v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  · intro z
    have hb : v j + ⟪p j,z-u j⟫ ≤ planes S hs u p v z :=
      Finset.le_sup' (fun i => v i + ⟪p i,z-u i⟫) hj
    have eq : f j + ⟪z-u j,z-u j⟫/(2*r) =
        (v j + ⟪p j,z-u j⟫) + ⟪z-x j,z-x j⟫/(2*r) := by
      simp only [u, v, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm z (p j), real_inner_comm (x j) (p j)]
      field_simp
      ring
    rw [eq]
    exact add_le_add_right hb _

/-- Squared vertical separation of the two lifted graphs, after subtracting
the optimal separation, consists of the two costs plus their squared sum. -/
theorem vertical_cost {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (a b : ℝ) :
    L/2*((M+(a+b)/(L*M))^2-M^2) = a+b+(a+b)^2/(2*L*M^2) := by
  field_simp
  ring

private theorem unit_interpolation (F : E → ℝ) (df : E → E)
    (lower : ∀ a b, F a + ⟪df a,b-a⟫ ≤ F b)
    (upper : ∀ a b, F b ≤ F a + ⟪df a,b-a⟫ + ⟪b-a,b-a⟫/2) (i j : E) :
    F i + ⟪df i,j-i⟫ + ⟪df j-df i,df j-df i⟫/2 ≤ F j := by
  let t := j - (df j - df i)
  have h := le_trans (lower i t) (upper j t)
  simp only [t, inner_sub_right, inner_sub_left, real_inner_comm (df j) (df i)] at h ⊢
  linarith only [h]

/-- A finite gradient trajectory has an explicit max-affine proximal model.
The proximal shadow dominates one further unit gradient step and is itself
dominated by the pre-step smooth objective. The identity holds for every
relaxation, including signed steps. -/
theorem gradient_shadow_transfer (S : Finset E) (star : E) (hstar : star ∈ S)
    (F : E → ℝ) (df : E → E) (atStar : df star = 0)
    (lower : ∀ a b, F a + ⟪df a, b-a⟫ ≤ F b)
    (upper : ∀ a b, F b ≤ F a + ⟪df a, b-a⟫ + ⟪b-a,b-a⟫/2) :
    let u := fun w => w - df w
    let v := fun w => F w - ⟪df w,df w⟫/2
    let g := planes S ⟨star,hstar⟩ u df v
    g star = F star ∧ (∀ z, g star ≤ g z) ∧ ∀ w ∈ S,
      (∀ z, g (u w) + ⟪u w-w,u w-w⟫/2 ≤ g z + ⟪z-w,z-w⟫/2) ∧
      F (u w) - F star ≤ g (u w) - g star ∧ g (u w) - g star ≤ F w - F star ∧
      ∀ h : ℝ, w + h • (u w-w) = w - h • df w := by
  classical
  dsimp only
  let u := fun w => w - df w
  let v := fun w => F w - ⟪df w,df w⟫/2
  let g := planes S ⟨star,hstar⟩ u df v
  change g star = F star ∧ (∀ z, g star ≤ g z) ∧ ∀ w ∈ S,
    (∀ z, g (u w) + ⟪u w-w,u w-w⟫/2 ≤ g z + ⟪z-w,z-w⟫/2) ∧
    F (u w) - F star ≤ g (u w) - g star ∧ g (u w) - g star ≤ F w - F star ∧
    ∀ h : ℝ, w + h • (u w-w) = w - h • df w
  have interp := unit_interpolation F df lower upper
  have plane (i j : E) : v i + ⟪df i,u j-u i⟫ ≤ v j := by
    simpa [u, v, div_eq_mul_inv, mul_comm] using shifted_support (1:ℝ) i j (df i) (df j) (F i) (F j)
      (by simpa [div_eq_mul_inv, mul_comm] using interp i j)
  have value (j : E) (hj : j ∈ S) : g (u j) = v j :=
    plane_value S ⟨star,hstar⟩ u df v (fun i _ t _ => plane i t) hj
  have eqStar : g star = F star := by simpa [u, v, atStar] using value star hstar
  refine ⟨eqStar, ?_, ?_⟩
  · intro z
    have h : v star + ⟪df star,z-u star⟫ ≤ g z :=
      Finset.le_sup' (fun i => v i + ⟪df i,z-u i⟫) hstar
    simpa [eqStar,v,atStar] using h
  · intro w hw
    have hval := value w hw
    have gap (z : E) : F w + ⟪z-u w,z-u w⟫/2 ≤ g z + ⟪z-w,z-w⟫/2 := by
      have h := (finite_moreau S ⟨star,hstar⟩ id df F (r := 1) (by norm_num)
        (fun i _ j _ => by simpa [div_eq_mul_inv, mul_comm] using interp i j) hw).2 z
      simpa [g, u, v, div_eq_mul_inv, mul_comm] using h
    have normw : ⟪u w-w,u w-w⟫ = ⟪df w,df w⟫ := by
      simp [u, sub_sub_cancel_left]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      rw [hval,normw]
      change F w - _/2 + _/2 ≤ _
      linarith [gap z, real_inner_self_nonneg (x := z-u w)]
    · rw [eqStar,hval]
      have h := upper w (u w)
      simp [u, v, sub_sub_cancel_left] at h ⊢
      linarith
    · rw [eqStar,hval]
      dsimp [v]
      linarith [real_inner_self_nonneg (x := df w)]
    · intro h
      simp [u, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

/-- For the explicit polyhedral second term, every sequence of genuine proximal
minimizers follows every prescribed gradient step and attains the two terminal
comparisons. No choice of minimizer can change the orbit. -/
theorem gradient_schedule (n : ℕ) (h : ℕ → ℝ) (z : ℕ → E) (star : E)
    (F : E → ℝ) (df : E → E) (atStar : df star = 0)
    (lower : ∀ a b, F a + ⟪df a, b-a⟫ ≤ F b)
    (upper : ∀ a b, F b ≤ F a + ⟪df a, b-a⟫ + ⟪b-a,b-a⟫/2)
    (gd : ∀ i < n, z (i+1) = z i - h i • df (z i)) :
    ∃ g : E → ℝ, g star = F star ∧ (∀ a, g star ≤ g a) ∧
      ∀ w y : ℕ → E, w 0 = z 0 →
      (∀ i ≤ n, ∀ u, g (y i) + ⟪y i-w i,y i-w i⟫/2 ≤ g u + ⟪u-w i,u-w i⟫/2) →
      (∀ i < n, w (i+1) = w i + h i • (y i-w i)) →
      (∀ i ≤ n, w i = z i ∧ y i = z i - df (z i)) ∧
      F (z n - df (z n)) - F star ≤ g (y n) - g star ∧
      g (y n) - g star ≤ F (z n) - F star := by
  classical
  let S := insert star ((Finset.range (n+1)).image z)
  have hs : star ∈ S := Finset.mem_insert_self _ _
  have visited (i : ℕ) (hi : i ≤ n) : z i ∈ S := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  let u := fun t => t - df t
  let v := fun t => F t - ⟪df t,df t⟫/2
  let g := planes S ⟨star,hs⟩ u df v
  have tr := gradient_shadow_transfer S star hs F df atStar lower upper
  refine ⟨g, tr.1, tr.2.1, ?_⟩
  intro w y start prox update
  have shadow (i : ℕ) (hi : i ≤ n) (eqw : w i = z i) : y i = u (z i) := by
    have p := prox i hi (u (z i))
    rw [eqw] at p
    have strong := finite_moreau S ⟨star,hs⟩ id df F (r := 1) (by norm_num)
      (fun a _ b _ => by simpa [div_eq_mul_inv, mul_comm] using unit_interpolation F df lower upper a b)
      (visited i hi)
    have eq0 : g (u (z i)) + ⟪u (z i)-z i,u (z i)-z i⟫/2 = F (z i) := by
      simpa [g, u, v, div_eq_mul_inv, mul_comm] using strong.1
    have sq : F (z i) + ⟪y i-u (z i),y i-u (z i)⟫/2 ≤ g (y i) + ⟪y i-z i,y i-z i⟫/2 := by
      simpa [g, u, v, div_eq_mul_inv, mul_comm] using strong.2 (y i)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    linarith [real_inner_self_nonneg (x := y i-u (z i))]
  have states (i : ℕ) (hi : i ≤ n) : w i = z i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have hlt : i < n := hi
      have hle : i ≤ n := Nat.le_of_lt hlt
      have eqw := ih hle
      rw [update i hlt, eqw, shadow i hle eqw, gd i hlt]
      exact (tr.2.2 (z i) (visited i hle)).2.2.2 (h i)
  have last := tr.2.2 (z n) (visited n le_rfl)
  refine ⟨fun i hi => ⟨states i hi, shadow i hi (states i hi)⟩, ?_⟩
  rw [shadow n le_rfl (states n le_rfl)]
  exact ⟨last.2.1, last.2.2.1⟩

#print axioms gradient_schedule
#print axioms gradient_shadow_transfer
#print axioms finite_moreau
#print axioms vertical_cost
end
end SilverDR.Polyhedral
