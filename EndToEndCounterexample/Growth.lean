import EndToEndCounterexample.Trajectory

/-! Restoring the denominators in the exact terminal certificate and its dyadic growth. -/
namespace SilverDR.Counterexample
noncomputable section

private theorem value_integer (n : ℤ) : value (integer n) = n := by simp [value,integer]

private theorem value_silver : value silver = rho := by simp [value,silver,rho]

theorem unitValue_pos : 0 < unitValue := by
  have h : 0 < value objectiveNum := lowerPos_sound _ (by decide)
  exact div_pos h (by norm_num [B,U])

/-- The exact integer numerator used by the original 71-fold comparison is the
numerator of the actual terminal objective after clearing positive denominators. -/
theorem base_violation : 71 * (1 / (4*rho^11)) < terminalScale 9 ^ 2 * unitValue := by
  have h := ratio_gt_71
  simp only [ratioExcess,value_minus,value_scale,value_times,value_pow,value_integer,
    value_silver,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] at h
  have Bpos : 0 < (B:ℝ) := by norm_num [B,U]
  have hd : (bridgeDen:ℝ) = 176 := by norm_num [bridgeDen]
  have hh : (heightScale:ℝ) = 100000 := by norm_num [heightScale]
  rw [hd,hh] at h
  change 0 < 4 * (rho^11 * (value (lastNum 9) * value (lastNum 9) * value objectiveNum)) -
    (71:ℝ) * 18 * 100000 * (B:ℝ)^2 * 176^(2*511) at h
  rw [terminal_exact,show 2^9-1 = 511 by decide, unitValue,div_pow]
  have hρ : 0 < 4*rho^11 := mul_pos (by norm_num) (pow_pos rho_pos _)
  have hden : 0 < ((176:ℝ)^511)^2 * (18*100000*(B:ℝ)^2) := by positivity
  rw [div_mul_div_comm, mul_one_div, div_lt_div_iff₀ hρ hden]
  rw [← pow_mul, show 511*2 = 2*511 by decide]
  linarith only [h]

set_option maxRecDepth 100000 in
theorem base_gt_three : 3 < terminalScale 9 := by
  have h := lowerPos_sound (minus (lastNum 9) (integer (3*bridgeDen^511))) (by decide)
  simp only [value_minus,value_integer,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    show (bridgeDen:ℝ) = 176 by norm_num [bridgeDen]] at h
  rw [terminal_exact, show 2^9-1 = 511 by decide,lt_div_iff₀ (by positivity : 0 < (176:ℝ)^511)]
  linarith only [h]

private theorem base_gt_one : 1 < terminalScale 9 := lt_trans (by norm_num) base_gt_three

theorem tail_eta {m : ℕ} (hm : 9 ≤ m) : 1 ≤ eta m := by
  apply le_trans _ (eta_mono hm)
  have h := lowerPos_sound _ tail_conditions.2.2.2
  rw [value_minus,value_integer,show (bridgeDen:ℝ) = 176 by norm_num [bridgeDen]] at h
  dsimp only [eta]; linarith

theorem scale_growth (n : ℕ) : terminalScale 9 ^ (2^n) ≤ terminalScale (9+n) := by
  exact dyadic_growth (R := fun j => terminalScale (9+j)) (eta := fun j => eta (9+j))
    (fun _ => rfl) (fun _ => tail_eta (by omega)) base_gt_one.le n

private theorem scale_ge_base (n : ℕ) : terminalScale 9 ≤ terminalScale (9+n) := by
  apply le_trans _ (scale_growth n)
  simpa only [pow_one] using pow_le_pow_right₀ base_gt_one.le n.one_le_two_pow

theorem later_violation (m : ℕ) (hm : 9 ≤ m) :
    71 * (1/(4*rho^(m+2))) < terminalScale m ^ 2 * unitValue := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hs := scale_ge_base n
  have hb := base_gt_one
  have h₁ : 4*rho^11 ≤ 4*rho^(9+n+2) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_right₀ (by linarith [rho_gt_two]) (by omega)
  have h₂ : 0 < 4*rho^11 := mul_pos (by norm_num) (pow_pos rho_pos _)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h₂ h₁) (by norm_num))
  exact lt_of_lt_of_le base_violation (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) hs 2) unitValue_pos.le)

/-- Uniformly for all sufficiently large dyadic horizons, the absolute gap exceeds M. -/
theorem gap_diverges : Filter.Tendsto (fun n => terminalScale (9+n)^2 * unitValue)
    Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (M/unitValue) base_gt_one
  filter_upwards [Filter.eventually_ge_atTop a] with n hn
  have hn' : a ≤ 2^n := hn.trans n.lt_two_pow.le
  have hp := (pow_le_pow_right₀ base_gt_one.le hn').trans (scale_growth n)
  have h1 := (base_gt_one.le.trans (scale_ge_base n))
  have hsq : terminalScale (9+n) ≤ terminalScale (9+n)^2 := by nlinarith [sq_nonneg (terminalScale (9+n)-1)]
  exact ((div_lt_iff₀ unitValue_pos).mp (ha.trans_le (hp.trans hsq))).le

end
end SilverDR.Counterexample
