import Counterexample

/-! The recursive silver list and the scales of the four-query blocks.
Splitting at the middle bridge avoids any assumptions about binary valuations. -/
namespace SilverDR.Counterexample
noncomputable section

theorem schedule_one : schedule 1 = [Real.sqrt 2] := by
  simp [schedule, rho]; ring_nf

theorem schedule_succ (k : ℕ) : schedule (k+2) =
    schedule (k+1) ++ (1 + rho^k) :: schedule (k+1) := by
  rw [schedule, pow_succ]
  have h : rho * (rho-2) = 1 := by linarith only [rho_sq]
  rw [mul_assoc,h,mul_one]

/-- Zero-based relaxation, including the paper's appended final 1. -/
def silverStep (k t : ℕ) : ℝ := (schedule k)[t]?.getD 1

theorem silverStep_final (k : ℕ) : silverStep k (2^k-1) = 1 := by
  have h := schedule_length k
  simp only [silverStep,List.getElem?_eq_none (by omega : (schedule k).length ≤ 2^k-1)]
  rfl

private theorem step_left {k t : ℕ} (ht : t+1 < 2^k) :
    silverStep (k+1) t = silverStep k t := by
  have h := schedule_length k
  simp [silverStep, schedule, List.getElem?_append_left (show t < (schedule k).length by omega)]

private theorem step_right (k t : ℕ) :
    silverStep (k+1) (2^k+t) = silverStep k t := by
  have h := schedule_length k
  simp only [silverStep, schedule, List.getElem?_append_right
    (show (schedule k).length ≤ 2^k+t by omega),
    show 2^k+t-(schedule k).length = t+1 by omega, List.getElem?_cons_succ]

private theorem step_mid (k : ℕ) : silverStep (k+2) (2^(k+1)-1) = 1+rho^k := by
  have h := schedule_length (k+1)
  rw [silverStep, schedule_succ, show 2^(k+1)-1 = (schedule (k+1)).length by omega]
  rw [List.getElem?_append_right (le_refl _),Nat.sub_self]; simp

def localStep (i : ℕ) : ℝ := if i = 1 then 2 else Real.sqrt 2

/-- The bridge between blocks j and j+1, read from the same binary subdivision as π. -/
def level : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, j => if j+1 < 2^m then level m j else if j+1 = 2^m then m else level m (j-2^m)

theorem internal_step (m j i : ℕ) (hj : j < 2^m) (hi : i < 3) :
    silverStep (m+2) (4*j+i) = localStep i := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    have he : schedule 2 = [Real.sqrt 2,2,Real.sqrt 2] := by
      rw [show 2 = 0+2 by decide, schedule_succ, schedule_one]; norm_num
    interval_cases i <;> simp [silverStep,he,localStep]
  | succ m ih =>
    rw [pow_succ] at hj
    have hp : 2^(m+2) = 4*2^m := by rw [pow_add]; ring
    by_cases h : j < 2^m
    · exact (step_left (k := m+2) (by omega)).trans (ih j h)
    · have h' : 4*j+i = 2^(m+2)+(4*(j-2^m)+i) := by omega
      rw [h',step_right]
      exact ih _ (by omega)

theorem bridge_step (m j : ℕ) (hj : j+1 < 2^m) :
    silverStep (m+2) (4*j+3) = 1+rho^(level m j+1) := by
  induction m generalizing j with
  | zero => simp at hj
  | succ m ih =>
    rw [pow_succ] at hj
    have hp : 2^(m+2) = 4*2^m := by rw [pow_add]; ring
    by_cases h : j+1 < 2^m
    · rw [level, if_pos h]
      exact (step_left (k := m+2) (by omega)).trans (ih j h)
    · rw [level, if_neg h]
      by_cases he : j+1 = 2^m
      · rw [if_pos he, show 4*j+3 = 2^(m+2)-1 by omega]
        exact step_mid (m+1)
      · rw [if_neg he, show 4*j+3 = 2^(m+2)+(4*(j-2^m)+3) by omega,step_right]
        exact ih _ (by omega)

def eta (ell : ℕ) : ℝ := value (bridge ell) / 176

theorem eta_eq (ell : ℕ) : eta ell = (31*rho^(ell+1)-1)/176 := by
  rw [eta,bridge,value_minus,value_scale,value_pow]
  simp [silver,integer,value,rho]

theorem eta_mono : Monotone eta := by
  intro i j hij
  rw [eta_eq,eta_eq]
  have h := pow_le_pow_right₀ (show 1 ≤ rho by linarith [rho_gt_two]) (Nat.succ_le_succ hij)
  change rho ^ (i+1) ≤ rho ^ (j+1) at h
  linarith

theorem eta_pos (i : ℕ) : 0 < eta i := by
  have := eta_mono (Nat.zero_le i)
  rw [eta_eq 0] at this
  norm_num at this
  linarith [rho_gt_two]

/-- Scale of the last block in a full subtree. -/
def terminalScale : ℕ → ℝ
  | 0 => 1
  | m+1 => eta m * terminalScale m ^ 2

/-- Ranges of consecutive blocks inherit the left half's scales. The right half
starts at the last left scale times the middle bridge factor. -/
def blockScale : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, j => if j < 2^m then blockScale m j
    else (terminalScale m * eta m) * blockScale m (j-2^m)

theorem scale_first (m : ℕ) : blockScale m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [blockScale, pow_pos (by decide : 0 < 2) m] using ih

theorem scale_last (m : ℕ) : blockScale m (2^m-1) = terminalScale m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hp : 0 < 2^m := pow_pos (by decide) _
    rw [blockScale, pow_succ, if_neg (by omega), show 2^m*2-1-2^m = 2^m-1 by omega, ih,
      terminalScale]
    ring

theorem scale_next (m j : ℕ) (hj : j+1 < 2^m) :
    blockScale m (j+1) = blockScale m j * eta (level m j) := by
  induction m generalizing j with
  | zero => simp at hj
  | succ m ih =>
    rw [pow_succ] at hj
    have hp : 0 < 2^m := pow_pos (by decide) _
    by_cases h : j+1 < 2^m
    · simpa [blockScale,level,h,show j < 2^m by omega] using ih j h
    · by_cases he : j+1 = 2^m
      · simp only [blockScale,level,if_neg h,if_pos he,if_pos (show j < 2^m by omega),
          show j+1-2^m = 0 by omega,scale_first,mul_one]
        rw [show j = 2^m-1 by omega,scale_last]
      · simp only [blockScale,level,if_neg h,if_neg he,if_neg (show ¬j < 2^m by omega),
          show j+1-2^m = (j-2^m)+1 by omega,ih (j-2^m) (by omega),mul_assoc]

theorem terminal_exact (m : ℕ) :
    terminalScale m = value (lastNum m) / (176:ℝ)^(2^m-1) := by
  induction m with
  | zero => norm_num [terminalScale,lastNum,value,integer]
  | succ m ih =>
    have hp : 0 < 2^m := pow_pos (by decide) _
    rw [terminalScale,ih,lastNum,value_times,value_times,eta,pow_succ 2 m,
      show 2^m*2-1 = ((2^m-1)+(2^m-1))+1 by omega,pow_succ (176:ℝ),pow_add]
    ring

end
end SilverDR.Counterexample
