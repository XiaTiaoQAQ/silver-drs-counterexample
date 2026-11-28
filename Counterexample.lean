import Polyhedral
import SilverTheory

/-! Integer verification of the four-query counterexample in the accompanying note.
All coordinates in the local table are read directly as integers. The two
components of K represent a + b sqrt(2). The sign test below is one-sided. -/
namespace SilverDR.Counterexample

structure K where
  a : Int
  b : Int
deriving Inhabited, DecidableEq, Repr

def integer (n : Int) : K := ⟨n, 0⟩
def plus (x y : K) : K := ⟨x.a+y.a, x.b+y.b⟩
def minus (x y : K) : K := ⟨x.a-y.a, x.b-y.b⟩
def times (x y : K) : K := ⟨x.a*y.a+2*x.b*y.b, x.a*y.b+x.b*y.a⟩
def scale (n : Int) (x : K) : K := ⟨n*x.a,n*x.b⟩
def silver : K := ⟨1,1⟩
def kpow (x : K) : Nat → K
  | 0 => integer 1
  | n+1 => times (kpow x n) x

def lowerPos (x : K) : Bool :=
  decide (0 < 1000000000000*x.a +
    (if x.b < 0 then 1414213562374 else 1414213562373)*x.b)

noncomputable def value (x : K) : ℝ := x.a + x.b*Real.sqrt 2

theorem value_plus (x y : K) : value (plus x y) = value x + value y := by
  simp [value,plus,Int.cast_add]; ring

theorem value_minus (x y : K) : value (minus x y) = value x - value y := by
  simp [value,minus,Int.cast_sub]; ring

theorem value_times (x y : K) : value (times x y) = value x * value y := by
  simp [value,times]
  linear_combination -(x.b:ℝ)*(y.b:ℝ)*SilverDR.sqrt_two_sq

theorem value_scale (n : Int) (x : K) : value (scale n x) = n * value x := by
  simp [scale,value]; ring

theorem value_pow (x : K) (n : Nat) : value (kpow x n) = value x ^ n := by
  induction n with
  | zero => simp [kpow,integer,value]
  | succ n ih => rw [kpow,value_times,ih,pow_succ]

theorem lowerPos_sound (x : K) (hx : lowerPos x = true) : 0 < value x := by
  have lo : (1414213562373:ℝ) ≤ 1000000000000 * Real.sqrt 2 := by
    nlinarith [SilverDR.sqrt_two_sq, Real.sqrt_nonneg 2]
  have hi : 1000000000000 * Real.sqrt 2 ≤ (1414213562374:ℝ) := by
    nlinarith [SilverDR.sqrt_two_sq, Real.sqrt_nonneg 2]
  unfold lowerPos at hx
  split at hx
  · rename_i hb
    have h : (0:Int) < 1000000000000*x.a + 1414213562374*x.b := of_decide_eq_true hx
    have hr : (0:ℝ) < 1000000000000*(x.a:ℝ)+1414213562374*(x.b:ℝ) := by exact_mod_cast h
    have hb' : (x.b:ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hb)
    have hle := mul_le_mul_of_nonpos_right hi hb'
    dsimp [value]; linarith
  · rename_i hb
    have h : (0:Int) < 1000000000000*x.a + 1414213562373*x.b := of_decide_eq_true hx
    have hr : (0:ℝ) < 1000000000000*(x.a:ℝ)+1414213562373*(x.b:ℝ) := by exact_mod_cast h
    have hb' : 0 ≤ (x.b:ℝ) := by exact_mod_cast (le_of_not_gt hb)
    have hle := mul_le_mul_of_nonneg_right lo hb'
    dsimp [value]; linarith

abbrev Vec := List K
def vec (xs : List Int) : Vec := xs.map integer
def vsub (x y : Vec) : Vec := List.zipWith minus x y
def vmul (a : K) (x : Vec) : Vec := x.map (times a)
def dot (x y : Vec) : K := (List.zipWith times x y).foldl plus (integer 0)

structure Pair where
  left : Vec
  right : Vec
deriving Inhabited

def pair (l r : List Int) : Pair := ⟨vec l,vec r⟩
def psub (x y : Pair) : Pair := ⟨vsub x.left y.left, vsub x.right y.right⟩
def pmul (a : K) (x : Pair) : Pair := ⟨vmul a x.left, vmul a x.right⟩
def pscale (a : Int) : Pair → Pair := pmul (integer a)
def pdot (x y : Pair) : K := plus (dot x.left y.left) (dot x.right y.right)

-- W and P below have denominator 11 * 65536. The numerator of D has
-- denominator 32 times that, and the sample locations and slopes use B.
def U : Int := 11*65536
def B : Int := 288*U
def heightScale : Int := 100000

def W : List Pair :=
  [pair [U,0,0] [0,0,0],
   pscale 11 (pair [29804,1327,13142] [-13900,-824,13499]),
   pscale 11 (pair [-3490,-25084,662] [-13187,2328,2039]),
   pair [0,0,0] [-2*65536,0,0]]

def P : List Pair := [
  pair [1031,6086,-1117] [82,-25,-1458],
  pair [43,29,71] [-224,27,-244],
  pair [-287,-605,531] [-3944,332,-497],
  pair [52,1,223] [-311,39,-450],
  pair [-29,72,-256] [-112,11,308]].map (pscale 11)

def D : List Pair := [
  pmul ⟨0,16⟩ (psub W[0]! W[1]!),
  pscale 16 (psub W[1]! W[2]!),
  pmul ⟨0,16⟩ (psub W[2]! W[3]!),
  pscale 31 W[3]!]

def Y (i : Nat) : Pair := psub (pscale 288 (psub W[i]! P[i]!)) (pscale 9 D[i]!)
def Q (i : Nat) : Pair := psub (pscale 9 D[i]!) (pscale 288 P[i]!)
def Z (i : Nat) : Pair :=
  if i = 4 then psub (Y 3) (pscale 160 P[4]!)
  else psub (pscale 288 W[i]!) (pscale 448 P[i]!)

structure Row where
  x : Pair
  p : Pair
  h : K
  c : K
deriving Inhabited

def mkRow (x p : Pair) (h : Int) : Row :=
  let vh := integer (B*B*h)
  ⟨x,p,vh,minus (scale heightScale (pdot p x)) vh⟩

def first : List Row := (List.range 5).map fun i =>
  mkRow (Z i) (pscale 288 P[i]!) ([48,40,3,55,1] : List Int)[i]!
def second : List Row := (List.range 4).map fun i =>
  mkRow (Y i) (Q i) ([16650,3505,2185,9] : List Int)[i]!

-- The j-th bridge scale is (31 rho^(j+1) - 1) / 176.
def bridge (j : Nat) : K := minus (scale 31 (kpow silver (j+1))) (integer 1)
def bridgeDen : Int := 176

def same (u v : Row) : K := minus (plus u.c v.h) (scale heightScale (pdot u.p v.x))

def forward (u v : Row) (e : K) : K :=
  minus (plus (scale (bridgeDen^2) u.c) (times (times e e) v.h))
    (times e (scale (bridgeDen*heightScale) (dot u.p.right v.x.left)))

def backward (u v : Row) (e : K) : K :=
  minus (plus (times (times e e) u.c) (scale (bridgeDen^2) v.h))
    (times e (scale (bridgeDen*heightScale) (dot u.p.left v.x.right)))

def rowOK (rows : List Row) (i : Nat) : Bool :=
  let u := rows[i]!
  let es := (List.range 9).map bridge
  lowerPos u.h && lowerPos u.c && (List.range rows.length).all fun j =>
    let v := rows[j]!
    (if i = j then decide (same u v = integer 0) else lowerPos (same u v)) &&
      es.all fun e => lowerPos (forward u v e) && lowerPos (backward u v e)

def allOK (rows : List Row) : Bool := (List.range rows.length).all (rowOK rows)

def lastNum : Nat → K
  | 0 => integer 1
  | j+1 => let n := lastNum j; times (times n n) (bridge j)

def objectiveNum : K :=
  plus (scale 18 (plus first[4]!.h second[3]!.h))
    (scale (5*heightScale) (pdot first[4]!.p first[4]!.p))

def ratioExcess (c : Nat) : K :=
  let n := lastNum 9
  minus (scale 4 (times (kpow silver 11) (times (times n n) objectiveNum)))
    (integer ((c:Int)*18*heightScale*B^2*bridgeDen^(2*511)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_supports : allOK first = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second_supports : allOK second = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bridge_signs : ((List.range 9).map bridge).all lowerPos = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ratio_gt_71 : 0 < value (ratioExcess 71) :=
  lowerPos_sound _ (by decide)

/-- For all later, increasing bridge scales, the two cross terms are already
dominated by the appropriate positive height or conjugate cost alone. -/
def tailOK (rows : List Row) : Bool :=
  let e := bridge 9
  rows.all fun u => rows.all fun v =>
    lowerPos (minus (times e v.h)
      (scale (bridgeDen*heightScale) (dot u.p.right v.x.left))) &&
    lowerPos (minus (times e u.c)
      (scale (bridgeDen*heightScale) (dot u.p.left v.x.right)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tail_conditions : tailOK first = true ∧ tailOK second = true ∧
    lowerPos (minus (lastNum 9) (integer (bridgeDen^511))) = true ∧
    lowerPos (minus (bridge 9) (integer bridgeDen)) = true := by decide

theorem local_support_values (rows : List Row) (cert : allOK rows = true)
    {i j ell : Nat} (hi : i < rows.length) (hj : j < rows.length) (he : ell < 9) :
    let u := rows[i]!
    let v := rows[j]!
    0 < value u.h ∧ 0 < value u.c ∧ 0 ≤ value (same u v) ∧
      0 < value (forward u v (bridge ell)) ∧ 0 < value (backward u v (bridge ell)) := by
  have hrow := (List.all_eq_true.mp cert) i (List.mem_range.mpr hi)
  simp only [rowOK, Id.run, Bool.and_eq_true, List.all_eq_true] at hrow
  obtain ⟨⟨hh,hc⟩,hall⟩ := hrow
  have hpair := hall j (List.mem_range.mpr hj)
  obtain ⟨hs,hb⟩ := hpair
  have hb' := hb (bridge ell) (List.mem_map.mpr ⟨ell,List.mem_range.mpr he,rfl⟩)
  refine ⟨lowerPos_sound _ hh,lowerPos_sound _ hc,?_,
    lowerPos_sound _ hb'.1, lowerPos_sound _ hb'.2⟩
  split at hs
  · have hz := of_decide_eq_true hs
    rw [hz]
    simp [integer,value]
  · exact (lowerPos_sound _ hs).le

/-- A neighboring-block plane after multiplying by the two scale factors. -/
theorem scaled_forward (r e c h cross : ℝ) (ok : 0 ≤ c+e^2*h-e*cross) :
    r*(r*e)*cross-r^2*c ≤ (r*e)^2*h := by
  nlinarith [mul_nonneg (sq_nonneg r) ok]

theorem scaled_backward (r e c h cross : ℝ) (ok : 0 ≤ e^2*c+h-e*cross) :
    (r*e)*r*cross-(r*e)^2*c ≤ r^2*h := by
  nlinarith [mul_nonneg (sq_nonneg r) ok]

/-- At the end of a block the original DRS update transfers the next initial
state into the shared site with a positive multiple, when the factor is positive. -/
theorem bridge_move {E : Type*} [AddCommGroup E] [Module ℝ E] (u : E)
    (r a b h : ℝ) :
    (-r*a) • u - h • (b • ((-r*a) • u)) = (r*(a*(b*h-1))) • u := by
  rw [smul_smul,smul_smul,← sub_smul]
  congr 1
  ring

theorem dyadic_growth {R eta : Nat → ℝ} (h : ∀ j, R (j+1) = eta j * R j ^ 2)
    (he : ∀ j, 1 ≤ eta j) (hr : 1 ≤ R 0) (j : Nat) :
    R 0 ^ (2^j) ≤ R j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hz : 0 ≤ R 0 := le_trans zero_le_one hr
    have hp : 0 ≤ R 0 ^ (2^j) := pow_nonneg hz _
    have hs : (R 0^(2^j))^2 ≤ R j^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ih) (add_nonneg hp (le_trans hp ih))]
    rw [pow_succ 2 j, pow_mul, h j]
    exact le_trans hs (le_mul_of_one_le_left (sq_nonneg _) (he j))

section Reconstruction
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def envelope (L : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  sInf (Set.range (fun t => φ t + L/2*⟪x-t,x-t⟫))

def IsUnitProx (f : E → ℝ) (w x : E) : Prop :=
  ∀ v, f x + ⟪x-w,x-w⟫/2 ≤ f v + ⟪v-w,v-w⟫/2

/-- A support of the unsmoothed convex function pins down the value and a
global supporting plane of its Moreau envelope on the whole real space. -/
theorem envelope_at_support (L : ℝ) (hL : 0 < L) (φ : E → ℝ)
    (hφ : ∀ v, 0 ≤ φ v) (z x p : E) (hp : p = L • (x-z))
    (hs : ∀ v, φ z + ⟪p,v-z⟫ ≤ φ v) :
    envelope L φ x = φ z+L/2*⟪x-z,x-z⟫ ∧
    ∀ v, envelope L φ x + ⟪p,v-x⟫ ≤ envelope L φ v := by
  have low (v : E) : φ z+L/2*⟪x-z,x-z⟫+⟪p,v-x⟫ ≤ envelope L φ v := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    have hn := mul_nonneg (show 0 ≤ L/2 by linarith)
      (real_inner_self_nonneg (x := (v-t)-(x-z)))
    have hd := hs t
    rw [hp] at hd ⊢
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm] at hd hn ⊢
    linarith only [hd, hn]
  have bounded : BddBelow (Set.range (fun t : E => φ t+L/2*⟪x-t,x-t⟫)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (hφ t) (mul_nonneg (by linarith) (real_inner_self_nonneg (x := x-t)))
  have upper : envelope L φ x ≤ φ z+L/2*⟪x-z,x-z⟫ := csInf_le bounded ⟨z,rfl⟩
  have eq := le_antisymm upper (by simpa using low x)
  exact ⟨eq, fun v => eq ▸ low v⟩

theorem prox_at_support (g : E → ℝ) (w y q : E) (hq : q = w-y)
    (hs : ∀ v, g y + ⟪q,v-y⟫ ≤ g v) : IsUnitProx g w y := by
  intro v
  have hd := hs v
  rw [hq] at hd
  have hn := real_inner_self_nonneg (x := v-y)
  simp only [inner_sub_left,inner_sub_right,real_inner_comm] at hn hd ⊢
  linarith only [hn,hd]

/-- The two certified supports imply the original, unrestricted proximal
minimizations. The first function is explicitly the infimum on the whole space. -/
theorem reconstruct_pair (L : ℝ) (hL : 0 < L) (φ g : E → ℝ)
    (hφ : ∀ v, 0 ≤ φ v) (w x y z p q : E) (hp : p = L • (x-z))
    (hw : p = w-x) (hq : q = (2:ℝ) • x-w-y)
    (hf : ∀ v, φ z + ⟪p,v-z⟫ ≤ φ v)
    (hg : ∀ v, g y + ⟪q,v-y⟫ ≤ g v) :
    IsUnitProx (envelope L φ) w x ∧ IsUnitProx g ((2:ℝ) • x-w) y := by
  exact ⟨prox_at_support _ w x p hw (envelope_at_support L hL φ hφ z x p hp hf).2,
    prox_at_support g _ y q hq hg⟩

end Reconstruction

#print axioms reconstruct_pair
#print axioms first_supports
#print axioms second_supports
#print axioms ratio_gt_71
#print axioms local_support_values
#print axioms tail_conditions
end SilverDR.Counterexample
