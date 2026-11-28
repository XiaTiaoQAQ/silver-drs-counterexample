import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A standalone SOS proof of conjecture 5.6 for two DRS rounds (four proximal evaluations).
The normalized smoothness bound is 2. All polynomial proofs run in the Lean kernel. -/
namespace SilverTwo
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "τ" => Real.sqrt 2

def X (w p : E) := w - p
def Y (w p q : E) := w - p - p - q
def W (w p q : E) := w - τ • p - τ • q

def smoothGap (a b : ℝ) (x y u v : E) : ℝ :=
  a - b - ⟪v, x-y⟫ - ⟪u-v, u-v⟫ / 4
def supportGap (a b : ℝ) (x y v : E) : ℝ := a - b - ⟪v, x-y⟫

/-- The ordinary tangent lower model and smooth quadratic upper model imply the
interpolation inequality, by evaluating both models at x - (df x - df y)/2. -/
theorem smoothGap_of_models (f : E → ℝ) (df : E → E)
    (lower : ∀ a b, f a + ⟪df a,b-a⟫ ≤ f b)
    (upper : ∀ a b, f b ≤ f a + ⟪df a,b-a⟫ + ⟪b-a,b-a⟫) (x y : E) :
    0 ≤ smoothGap (f x) (f y) x y (df x) (df y) := by
  let z := x - (1/2 : ℝ) • (df x - df y)
  have lo := lower y z
  have hi := upper x z
  have h := le_trans lo hi
  simp only [z, smoothGap, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (df x) (df y)] at h ⊢
  linarith only [h]

set_option maxHeartbeats 8000000 in
private theorem certificate (w p q u v t : E) (F₀ F₁ F₂ Fᵧ G₀ G₁ G₂ : ℝ)
    (h0 : 0 ≤ smoothGap F₀ F₁ (0:E) (X w p) (0:E) p)
    (h1 : 0 ≤ smoothGap F₀ F₂ (0:E) (X (W w p q) u) (0:E) u)
    (h2 : 0 ≤ smoothGap F₀ Fᵧ (0:E) (Y (W w p q) u v) (0:E) t)
    (h3 : 0 ≤ smoothGap F₁ F₀ (X w p) (0:E) p (0:E))
    (h4 : 0 ≤ smoothGap F₁ F₂ (X w p) (X (W w p q) u) p u)
    (h5 : 0 ≤ smoothGap F₁ Fᵧ (X w p) (Y (W w p q) u v) p t)
    (h7 : 0 ≤ smoothGap F₂ F₁ (X (W w p q) u) (X w p) u p)
    (h8 : 0 ≤ smoothGap F₂ Fᵧ (X (W w p q) u) (Y (W w p q) u v) u t)
    (h12 : 0 ≤ supportGap G₀ G₁ (0:E) (Y w p q) q)
    (h13 : 0 ≤ supportGap G₀ G₂ (0:E) (Y (W w p q) u v) v)
    (h14 : 0 ≤ supportGap G₁ G₂ (Y w p q) (Y (W w p q) u v) v)
    (h15 : 0 ≤ supportGap G₂ G₁ (Y (W w p q) u v) (Y w p q) q)
    : Fᵧ + G₂ - (F₀ + G₀) ≤ ((τ-1)/4) * ⟪w,w⟫ := by
  have lo : (7:ℝ)/5 ≤ τ := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hi : τ ≤ (10:ℝ)/7 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have sq : τ^2 = 2 := Real.sq_sqrt (by norm_num)
  have cu : τ^3 = 2*τ := by rw [pow_succ, sq]
  have pow4 : τ^4 = 4 := by rw [show τ^4 = τ^2 * τ^2 by ring, sq]; ring
  have pow5 : τ^5 = 4*τ := by rw [show τ^5 = τ^3 * τ^2 by ring, cu, sq]; ring
  have pow6 : τ^6 = 8 := by rw [show τ^6 = τ^4 * τ^2 by ring, pow4, sq]; ring
  have pow7 : τ^7 = 8*τ := by rw [show τ^7 = τ^5 * τ^2 by ring, pow5, sq]; ring
  let z1 : E := p + ((10 + τ)/21) • (q - ((τ-1)/2) • w) + ((2 + 83*τ)/142) • u + ((270 + 839*τ)/1491) • (v - ((τ-1)/2) • w) + ((95 + 286*τ)/852) • t
  let z2 : E := (q - ((τ-1)/2) • w) + ((15363 + 9789*τ)/12466) • u + ((3499 + 7249*τ)/6233) • (v - ((τ-1)/2) • w) + ((25500 + 7481*τ)/49864) • t
  let z3 : E := u + ((202046 + 25854*τ)/687201) • (v - ((τ-1)/2) • w) + ((1440194 - 671301*τ)/2748804) • t
  let z4 : E := (v - ((τ-1)/2) • w) + ((255586478 + 657361557*τ)/1942592516) • t
  let z5 : E := t
  have w0 : 0 ≤ ((10 - 5*τ)/13) := by linarith only [lo,hi]
  have w1 : 0 ≤ ((-1 + 7*τ)/13) := by linarith only [lo,hi]
  have w2 : 0 ≤ ((-5 + 9*τ)/26) := by linarith only [lo,hi]
  have w3 : 0 ≤ ((-1 + τ)/2) := by linarith only [lo,hi]
  have w4 : 0 ≤ ((13 - 7*τ)/13) := by linarith only [lo,hi]
  have w5 : 0 ≤ ((13 - 9*τ)/26) := by linarith only [lo,hi]
  have w7 : 0 ≤ (3/13 : ℝ) := by norm_num
  have w8 : 0 ≤ (9/13 : ℝ) := by norm_num
  have w12 : 0 ≤ ((44 - 11*τ)/91) := by linarith only [lo,hi]
  have w13 : 0 ≤ ((47 + 11*τ)/91) := by linarith only [lo,hi]
  have w14 : 0 ≤ ((58 - 11*τ)/91) := by linarith only [lo,hi]
  have w15 : 0 ≤ (2/13 : ℝ) := by norm_num
  have d1 : 0 ≤ ((39 - 21*τ)/26) := by linarith only [lo,hi]
  have d2 : 0 ≤ ((695 - 298*τ)/1911) := by linarith only [lo,hi]
  have d3 : 0 ≤ ((-259296 + 5812959*τ)/23012236) := by linarith only [lo,hi]
  have d4 : 0 ≤ ((-1942373 + 1841122*τ)/8933613) := by linarith only [lo,hi]
  have d5 : 0 ≤ ((393115285 - 240835644*τ)/3885185032) := by linarith only [lo,hi]
  let total := ((10 - 5*τ)/13) * smoothGap F₀ F₁ (0:E) (X w p) (0:E) p +
    ((-1 + 7*τ)/13) * smoothGap F₀ F₂ (0:E) (X (W w p q) u) (0:E) u +
    ((-5 + 9*τ)/26) * smoothGap F₀ Fᵧ (0:E) (Y (W w p q) u v) (0:E) t +
    ((-1 + τ)/2) * smoothGap F₁ F₀ (X w p) (0:E) p (0:E) +
    ((13 - 7*τ)/13) * smoothGap F₁ F₂ (X w p) (X (W w p q) u) p u +
    ((13 - 9*τ)/26) * smoothGap F₁ Fᵧ (X w p) (Y (W w p q) u v) p t +
    (3/13) * smoothGap F₂ F₁ (X (W w p q) u) (X w p) u p +
    (9/13) * smoothGap F₂ Fᵧ (X (W w p q) u) (Y (W w p q) u v) u t +
    ((44 - 11*τ)/91) * supportGap G₀ G₁ (0:E) (Y w p q) q +
    ((47 + 11*τ)/91) * supportGap G₀ G₂ (0:E) (Y (W w p q) u v) v +
    ((58 - 11*τ)/91) * supportGap G₁ G₂ (Y w p q) (Y (W w p q) u v) v +
    (2/13) * supportGap G₂ G₁ (Y (W w p q) u v) (Y w p q) q +
    ((39 - 21*τ)/26) * ⟪z1,z1⟫ +
    ((695 - 298*τ)/1911) * ⟪z2,z2⟫ +
    ((-259296 + 5812959*τ)/23012236) * ⟪z3,z3⟫ +
    ((-1942373 + 1841122*τ)/8933613) * ⟪z4,z4⟫ +
    ((393115285 - 240835644*τ)/3885185032) * ⟪z5,z5⟫
  have nonneg : 0 ≤ total := by
    dsimp only [total]
    repeat' apply add_nonneg
    all_goals apply mul_nonneg <;> first | assumption | exact real_inner_self_nonneg
  have identity : ((τ-1)/4) * ⟪w,w⟫ - (Fᵧ + G₂ - (F₀ + G₀)) = total := by
    simp only [total, z1, z2, z3, z4, z5, smoothGap, supportGap, X, Y, W,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_zero_left, inner_zero_right,
      real_inner_comm w p, real_inner_comm w q, real_inner_comm w u, real_inner_comm w v, real_inner_comm w t,
      real_inner_comm p q, real_inner_comm p u, real_inner_comm p v, real_inner_comm p t,
      real_inner_comm q u, real_inner_comm q v, real_inner_comm q t,
      real_inner_comm u v, real_inner_comm u t,
      real_inner_comm v t]
    ring_nf
    simp only [sq, cu, pow4, pow5, pow6, pow7]
    ring
  exact sub_nonneg.mp (identity ▸ nonneg)

/-- f satisfies the convex tangent and smooth quadratic models at smoothness 2; g is finite on
D and has the indicated supporting slopes at the two shadows. The proximal equations are
encoded as X=w-p, Y=2X-w-q. Both optimal slopes are centered to zero. -/
theorem two_queries (f g : E → ℝ) (df : E → E) (D : Set E) (w p q u v : E)
    (lower : ∀ a b, f a + ⟪df a,b-a⟫ ≤ f b)
    (upper : ∀ a b, f b ≤ f a + ⟪df a,b-a⟫ + ⟪b-a,b-a⟫)
    (h0 : df 0 = 0) (hp : df (X w p) = p) (hu : df (X (W w p q) u) = u)
    (d0 : (0:E) ∈ D) (d1 : Y w p q ∈ D) (d2 : Y (W w p q) u v ∈ D)
    (hq : ∀ a ∈ D, 0 ≤ supportGap (g a) (g (Y w p q)) a (Y w p q) q)
    (hv : ∀ a ∈ D, 0 ≤ supportGap (g a) (g (Y (W w p q) u v)) a (Y (W w p q) u v) v) :
    f (Y (W w p q) u v) + g (Y (W w p q) u v) - (f 0 + g 0) ≤
      ⟪w,w⟫ / (4*(1+τ)) := by
  have hf := smoothGap_of_models f df lower upper
  have sq : τ^2 = 2 := Real.sq_sqrt (by norm_num)
  have c : (τ-1)/4 = 1/(4*(1+τ)) := by
    apply (eq_div_iff (by positivity)).2
    nlinarith only [sq]
  rw [one_div] at c
  rw [div_eq_mul_inv, ← c, mul_comm]
  apply certificate w p q u v (df (Y (W w p q) u v))
    (f 0) (f (X w p)) (f (X (W w p q) u)) (f (Y (W w p q) u v))
    (g 0) (g (Y w p q)) (g (Y (W w p q) u v))
  · simpa only [h0, hp, hu] using hf (0:E) (X w p)
  · simpa only [h0, hp, hu] using hf (0:E) (X (W w p q) u)
  · simpa only [h0, hp, hu] using hf (0:E) (Y (W w p q) u v)
  · simpa only [h0, hp, hu] using hf (X w p) (0:E)
  · simpa only [h0, hp, hu] using hf (X w p) (X (W w p q) u)
  · simpa only [h0, hp, hu] using hf (X w p) (Y (W w p q) u v)
  · simpa only [h0, hp, hu] using hf (X (W w p q) u) (X w p)
  · simpa only [h0, hp, hu] using hf (X (W w p q) u) (Y (W w p q) u v)
  · exact hq _ d0
  · exact hv _ d0
  · exact hv _ d1
  · exact hq _ d2

#print axioms two_queries
end
end SilverTwo
