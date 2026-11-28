import OMAReductions.R_oeis_a070542_R1_H2_R1
import Mathlib

/-! The step fails at n = 53: a prime p with 53 < 2 p and 3 p ≤ 106 is 29 or 31,
and 106 - 29 = 77 = 7 * 11, 106 - 31 = 75 = 3 * 25 are not prime. -/

theorem OMA.disproof : ¬ OMA.R_oeis_a070542_R1_H2_R1.H2 := by
  intro h
  obtain ⟨p, q, hp, hq, h1, h2, rfl⟩ := h 53 (by norm_num)
  have hlo : 27 ≤ p := by omega
  have hhi : p ≤ 35 := by omega
  interval_cases p <;> revert hp hq <;> norm_num
