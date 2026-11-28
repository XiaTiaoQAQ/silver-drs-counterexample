import SilverTheory
import Mathlib.Tactic.LinearCombination

namespace SilverDR.Quadratic
open SilverDR
noncomputable section

def polynomial (k : ℕ) (t : ℝ) : ℝ := ((schedule k).map (fun h => 1-h*t)).prod
def denominator (s t : ℝ) : ℝ := 1 + (s-1)*t + s*(s-1)*t^2

private theorem denominator_step {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-(1+s*(rho-2))*t)^2 * denominator (rho*s) t ≤ (denominator s t)^2 := by
  let C := (rho+4)*s^3 + (2*rho-2)*s^2 - rho*s
  have rbig : (9:ℝ)/4 ≤ rho := by
    unfold rho
    nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
  have h0 : s/4 ≤ 1+s*(rho-2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ rho-9/4)]
  have s3 : s ≤ s^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg s), sq_nonneg (s-1)]
  have hC : s^3 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sub_nonneg.mpr s3) rho_pos.le,
      mul_nonneg (by linarith : 0 ≤ 2*rho-2) (sq_nonneg s),
      pow_nonneg (by linarith : 0 ≤ s) 3]
  have hmid : (s-1)^2*t ≤ s^2*t := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht
  have hp : 0 ≤ (1+s*(rho-2))-(s-1)^2*t+C*t^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ s) (sq_nonneg (s*t-1/2)),
      mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg t)]
  have id : (denominator s t)^2 - (1-(1+s*(rho-2))*t)^2 * denominator (rho*s) t
      = t*(1-t)*((1+s*(rho-2))-(s-1)^2*t+C*t^2) := by
    unfold denominator C
    linear_combination
      (-s^2*t^3*(rho^2*s^2*t-2*rho*s^2*t+rho*s*t-rho*s+s^2*t+2*s*t-2*s-t+1)) * rho_sq
  exact sub_nonneg.mp (id ▸ mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) hp)

/-- The actual silver polynomial obeys a uniform bound on the whole scalar spectrum. -/
theorem scalar_silver (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (polynomial k t)^2 * denominator (rho^k) t ≤ 1 := by
  induction k with
  | zero => simp [polynomial, schedule, denominator]
  | succ k ih =>
    let s := rho^k
    have hs : 1 ≤ s := one_le_pow₀ (by linarith [rho_gt_two] : (1:ℝ) ≤ rho)
    have hd : 0 ≤ denominator s t := by
      unfold denominator
      have hsm := sub_nonneg.mpr hs
      positivity
    have hnon : 0 ≤ (polynomial k t)^2 * denominator s t := mul_nonneg (sq_nonneg _) hd
    have hi : ((polynomial k t)^2*denominator s t)^2 ≤ 1 := by
      have hi' : (polynomial k t)^2 * denominator s t ≤ 1 := ih
      nlinarith [mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 1+(polynomial k t)^2*denominator s t by linarith)]
    have rec : polynomial (k+1) t = (polynomial k t)^2*(1-(1+s*(rho-2))*t) := by
      simp only [polynomial, schedule, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, s]
      ring
    rw [rec, pow_succ rho k, mul_comm (rho^k) rho]
    calc
      _ = (polynomial k t)^4 * ((1-(1+s*(rho-2))*t)^2 * denominator (rho*s) t) := by ring
      _ ≤ (polynomial k t)^4 * (denominator s t)^2 :=
        mul_le_mul_of_nonneg_left (denominator_step hs ht ht') (by positivity)
      _ = ((polynomial k t)^2*denominator s t)^2 := by ring
      _ ≤ 1 := hi

#print axioms scalar_silver
end
end SilverDR.Quadratic
