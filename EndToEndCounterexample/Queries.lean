import EndToEndCounterexample.Interpolation

/-! The local query equations in the same integer units as the supporting rows. -/
namespace SilverDR.Counterexample
noncomputable section
open scoped RealInnerProductSpace

def wRow (i : ℕ) := pscale 288 W[i]!
def xRow (i : ℕ) := pscale 288 (psub W[i]! P[i]!)
def yRow (i : ℕ) := second[i]!.x
def pRow (i : ℕ) := first[i]!.p
def zRow (i : ℕ) := first[i]!.x
def qRow (i : ℕ) := second[i]!.p
def stepKey (i : ℕ) : K := if i = 1 then integer 2 else ⟨0,1⟩

private theorem value_stepKey (i : ℕ) : value (stepKey i) = localStep i := by
  unfold stepKey localStep; split <;> norm_num [integer,value]

set_option maxRecDepth 10000 in
/-- These identities are small coordinate equalities in ℤ[√2]. They use the points
and slopes of the actual support lists, including the extra terminal envelope row. -/
private theorem query_keys : ∀ (i : Fin 4) (s : Bool) (k : Fin 3),
    let c := fun v => coordinate v s k
    c (pRow i) = minus (c (wRow i)) (c (xRow i)) ∧
    scale 5 (c (pRow i)) = scale 9 (minus (c (xRow i)) (c (zRow i))) ∧
    c (qRow i) = minus (minus (scale 2 (c (xRow i))) (c (wRow i))) (c (yRow i)) := by decide

set_option maxRecDepth 10000 in
private theorem step_keys : ∀ (i : Fin 3) (s : Bool) (k : Fin 3),
    let c := fun v => coordinate v s k
    c (wRow (i.val+1)) = plus (c (wRow i)) (times (stepKey i) (minus (c (yRow i)) (c (xRow i)))) := by
  decide

set_option maxRecDepth 10000 in
private theorem end_keys : ∀ (s : Bool) (k : Fin 3),
    let c := fun v => coordinate v s k
    scale 5 (c (pRow 4)) = scale 9 (minus (c (yRow 3)) (c (zRow 4))) ∧
    scale 32 (minus (c (yRow 3)) (c (xRow 3))) = scale (-31) (c (wRow 3)) := by decide

private theorem local_ext {u v : Local} (h : ∀ b k, u b k = v b k) : u = v :=
  funext fun b => PiLp.ext (h b)

theorem local_queries (i : Fin 4) :
    readPair (pRow i) = readPair (wRow i) - readPair (xRow i) ∧
    readPair (pRow i) = (9/5:ℝ) • (readPair (xRow i) - readPair (zRow i)) ∧
    readPair (qRow i) = (2:ℝ) • readPair (xRow i) - readPair (wRow i) - readPair (yRow i) := by
  refine ⟨local_ext fun s k => ?_,local_ext fun s k => ?_,local_ext fun s k => ?_⟩
  · change readPair _ s k = readPair _ s k - readPair _ s k
    simpa only [read_coordinate,value_minus] using congrArg value (query_keys i s k).1
  · change readPair _ s k = (9/5:ℝ) * (readPair _ s k - readPair _ s k)
    simp only [read_coordinate]
    have h := congrArg value (query_keys i s k).2.1
    simp only [value_scale,value_minus,Int.cast_ofNat] at h
    linarith only [h]
  · change readPair _ s k = 2 * readPair _ s k - readPair _ s k - readPair _ s k
    simpa only [read_coordinate,value_scale,value_minus,Int.cast_ofNat] using
      congrArg value (query_keys i s k).2.2

theorem local_update (i : Fin 3) : readPair (wRow (i.val+1)) =
    readPair (wRow i) + localStep i • (readPair (yRow i) - readPair (xRow i)) := by
  apply local_ext; intro s k
  change readPair _ s k = readPair _ s k + localStep i * (readPair _ s k - readPair _ s k)
  simpa only [read_coordinate,value_plus,value_times,value_minus,value_stepKey] using
    congrArg value (step_keys i s k)

theorem local_terminal :
    readPair (pRow 4) = (9/5:ℝ) • (readPair (yRow 3) - readPair (zRow 4)) ∧
    readPair (yRow 3) - readPair (xRow 3) = (-31/32:ℝ) • readPair (wRow 3) := by
  constructor <;> apply local_ext <;> intro s k
  · change readPair _ s k = (9/5:ℝ) * (readPair _ s k - readPair _ s k)
    simp only [read_coordinate]
    have h := congrArg value (end_keys s k).1
    simp only [value_scale,value_minus,Int.cast_ofNat] at h
    linarith only [h]
  · change readPair _ s k - readPair _ s k = (-31/32:ℝ) * readPair _ s k
    simp only [read_coordinate]
    have h := congrArg value (end_keys s k).2
    simp only [value_scale,value_minus,Int.cast_neg,Int.cast_ofNat] at h
    linarith only [h]

def axis (s : Bool) : Local := fun b => if b = s then EuclideanSpace.single 0 1 else 0

private theorem boundary_states :
    readPair (wRow 0) = (B:ℝ) • axis false ∧
    readPair (wRow 3) = ((-2/11:ℝ)*(B:ℝ)) • axis true := by
  constructor <;> apply local_ext <;> intro s k
  · change readPair _ s k = (B:ℝ) * axis false s k
    cases s <;> fin_cases k <;> norm_num [axis, EuclideanSpace.single_apply,
      read_coordinate,coordinate,wRow,W,pscale,pmul,vmul,pair,vec,integer,times,value,U,B,Fin.ext_iff]
  · change readPair _ s k = ((-2/11:ℝ)*(B:ℝ)) * axis true s k
    cases s <;> fin_cases k <;> norm_num [axis, EuclideanSpace.single_apply,
      read_coordinate,coordinate,wRow,W,pscale,pmul,vmul,pair,vec,integer,times,value,U,B,Fin.ext_iff]

private theorem axis_left {m : ℕ} (j : Block m) :
    embed j (axis false) = flatten m (siteMap j.castSucc (EuclideanSpace.single 0 1)) := by
  simp [embed_apply,axis]
private theorem axis_right {m : ℕ} (j : Block m) :
    embed j (axis true) = flatten m (siteMap j.succ (EuclideanSpace.single 0 1)) := by
  simp [embed_apply,axis]

theorem norm_initial {m : ℕ} (j : Block m) (hj : j.val = 0) :
    ‖place j (readPair (wRow 0))‖ = 1 := by
  rw [place_apply,boundary_states.1,map_smul,smul_smul,factor,hj,scale_first]
  norm_num only [B,U,Int.cast_mul,Int.cast_ofNat,one_div,inv_mul_cancel₀ (by norm_num :
    (288*(11*65536):ℝ) ≠ 0),one_smul]
  rw [axis_left,LinearIsometryEquiv.norm_map]
  change ‖(WithLp.equiv 2 _).symm (Pi.single (f := fun _ => Site) j.castSucc
    (EuclideanSpace.single (0 : Fin 3) (1:ℝ)))‖ = 1
  rw [PiLp.norm_equiv_symm_single,EuclideanSpace.norm_single]
  norm_num

theorem block_transfer {m : ℕ} {j k : Block m} (hj : j.val+1 = k.val) :
    let h := 1 + rho^(level m j+1)
    place k (readPair (wRow 0)) = place j (readPair (wRow 3)) +
      h • (place j (readPair (yRow 3)) - place j (readPair (xRow 3))) := by
  dsimp only
  rw [← map_sub,local_terminal.2,map_smul,boundary_states.1,boundary_states.2]
  simp only [place_apply,map_smul,axis_left,axis_right,smul_smul,← add_smul]
  have eq : j.succ = k.castSucc := Fin.ext hj
  rw [eq,factor_next hj,eta_eq]
  congr 1
  ring

end
end SilverDR.Counterexample
