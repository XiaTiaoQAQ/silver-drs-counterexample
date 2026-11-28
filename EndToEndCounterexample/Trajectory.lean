import EndToEndCounterexample.Queries
import EndToEndCounterexample.Moreau

/-! Actual DRS oracles, their trajectory, and the exact last objective. -/
namespace SilverDR.Counterexample
noncomputable section
open scoped RealInnerProductSpace

def smoothF (m : ℕ) : Ambient m → ℝ := envelope (9/5) (tableMax m first)
def polyG (m : ℕ) : Ambient m → ℝ := tableMax m second

theorem smoothF_eq (m : ℕ) (x : Ambient m) : smoothF m x =
    sInf (Set.range (fun z => tableMax m first z + (9/10:ℝ)*‖x-z‖^2)) := by
  simp only [smoothF,envelope,real_inner_self_eq_norm_sq,show (9/5/2:ℝ) = 9/10 by norm_num]

/-- The extensions outside the finite run just make the three sequences total. -/
def path (m : ℕ) (row : ℕ → Pair) (t : ℕ) : Ambient m :=
  if h : t/4 < 2^m then place (m := m) ⟨t/4,h⟩ (readPair (row (t%4))) else 0

theorem path_at {m : ℕ} (row : ℕ → Pair) (j : Block m) (i : ℕ) (hi : i < 4) :
    path m row (4*j.val+i) = place j (readPair (row i)) := by
  simp only [path,show (4*j.val+i)/4 = j.val by omega, show (4*j.val+i)%4 = i by omega,
    dif_pos j.isLt]

private theorem query_at {m : ℕ} (j : Block m) (i : Fin 4) :
    IsUnitProx (smoothF m) (place j (readPair (wRow i))) (place j (readPair (xRow i))) ∧
    IsUnitProx (polyG m) ((2:ℝ) • place j (readPair (xRow i)) - place j (readPair (wRow i)))
      (place j (readPair (yRow i))) := by
  let a : Fin first.length := ⟨i.val,show i.val < 5 by omega⟩
  let b : Fin second.length := ⟨i.val,i.isLt⟩
  have h := local_queries i
  apply reconstruct_pair (9/5) (by norm_num) _ _ (table_nonneg m first)
    _ _ _ (place j (readPair (zRow i))) (place j (readPair (pRow i))) (place j (readPair (qRow i)))
  · rw [h.2.1,map_smul,map_sub]
  · rw [h.1,map_sub]
  · rw [h.2.2,map_sub,map_sub,map_smul]
  · exact (sample first_valid j a).2
  · exact (sample second_valid j b).2

/-- Algorithm 2 with γ = 1, unit initial radius and the paper's zero-based silver updates. -/
structure SilverRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (f g : E → ℝ) (w x y : ℕ → E) : Prop where
  radius : ‖w 0 - 0‖ = 1
  queries : ∀ t < 2^k, IsUnitProx f (w t) (x t) ∧ IsUnitProx g ((2:ℝ) • x t-w t) (y t)
  updates : ∀ t < 2^k-1, w (t+1) = w t + silverStep k t • (y t-x t)

theorem actual_run (m : ℕ) : SilverRun (m+2) (smoothF m) (polyG m)
    (path m wRow) (path m xRow) (path m yRow) := by
  have hN : 2^(m+2) = 4*2^m := by rw [pow_add]; ring
  constructor
  · let j : Block m := ⟨0,pow_pos (by decide) _⟩
    change ‖path m wRow (4*j.val+0) - 0‖ = 1
    rw [path_at _ _ _ (by decide),sub_zero]
    exact norm_initial j rfl
  · intro t ht
    let j : Block m := ⟨t/4,by omega⟩
    let i : Fin 4 := ⟨t%4,by omega⟩
    have ht' : t = 4*j.val+i.val := by dsimp [i,j]; omega
    rw [ht']
    simp only [path_at _ j i.val i.isLt]
    exact query_at j i
  · intro t ht
    let j : Block m := ⟨t/4,by omega⟩
    let i := t%4
    have hi : i < 4 := Nat.mod_lt _ (by decide)
    have ht' : t = 4*j.val+i := by dsimp [j,i]; omega
    rw [ht']
    simp only [path_at _ j i hi]
    by_cases hs : i < 3
    · rw [Nat.add_assoc,path_at _ j (i+1) (by omega),internal_step m j i j.isLt hs]
      simpa only [map_add,map_smul,map_sub] using congrArg (place j) (local_update ⟨i,hs⟩)
    · have he : i = 3 := by omega
      rw [he]
      have hj : j.val+1 < 2^m := by omega
      let k : Block m := ⟨j.val+1,hj⟩
      rw [show 4*j.val+3+1 = 4*k.val+0 by dsimp [k]; omega,path_at _ k 0 (by decide),
        bridge_step m j hj]
      exact block_transfer (j := j) (k := k) rfl

/-- Terminal objective of a unit-scale block, with both coordinate denominators restored. -/
def unitValue : ℝ := value objectiveNum / (18*100000*(B:ℝ)^2)

private theorem terminal_sample {m : ℕ} (j : Block m) :
    let y := place j (readPair (yRow 3))
    smoothF m y + polyG m y = blockScale m j ^ 2 * unitValue := by
  let z := place j (readPair (zRow 4))
  let y := place j (readPair (yRow 3))
  let p := place j (readPair (pRow 4))
  change smoothF m y + polyG m y = _
  have hp : p = (9/5:ℝ) • (y-z) := by
    dsimp [p,y,z]; rw [local_terminal.1,map_smul,map_sub]
  have ep := envelope_at_support (9/5) (by norm_num) _ (table_nonneg m first)
    z y p hp (sample first_valid j (4 : Fin 5)).2
  have hz : tableMax m first z = factor j ^ 2 * height first[4]! :=
    (sample first_valid j (4 : Fin 5)).1
  have hy : polyG m y = factor j ^ 2 * height second[3]! :=
    (sample second_valid j (3 : Fin 4)).1
  have delta : y-z = (5/9:ℝ) • p := by rw [hp,smul_smul]; norm_num
  have pp : ⟪p,p⟫ = factor j ^ 2 * value (pdot first[4]!.p first[4]!.p) := by
    change ⟪place j (readPair (pRow 4)),place j (readPair (pRow 4))⟫ = _
    simp only [place_apply,real_inner_smul_left,real_inner_smul_right]
    rw [embed_same j (u := pRow 4) (v := pRow 4) (first_valid.data (4 : Fin 5)).2.1 (first_valid.data (4 : Fin 5)).2.1]
    change _ = factor j ^ 2 * value (pdot (pRow 4) (pRow 4))
    ring
  rw [smoothF,ep.1,hy,hz,delta,real_inner_smul_left,real_inner_smul_right,pp]
  simp only [unitValue,objectiveNum,value_plus,value_scale,Int.cast_mul,Int.cast_ofNat,
    show (heightScale:ℝ) = 100000 by norm_num [heightScale],height,factor]
  ring

theorem terminal_value (m : ℕ) :
    let y := path m yRow (2^(m+2)-1)
    smoothF m y + polyG m y = terminalScale m ^ 2 * unitValue := by
  have hp : 0 < 2^m := pow_pos (by decide) _
  let j : Block m := ⟨2^m-1,by omega⟩
  have h : 2^(m+2)-1 = 4*j.val+3 := by dsimp [j]; rw [pow_add]; omega
  dsimp only
  rw [h,path_at _ j 3 (by decide),terminal_sample]
  rw [show j.val = 2^m-1 by rfl,scale_last]

end
end SilverDR.Counterexample
