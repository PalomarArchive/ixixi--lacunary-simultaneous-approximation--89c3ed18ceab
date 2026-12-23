module

import LacunaryReturn

open LacunaryReturn Real

example : returnTime 2 (2 * log 2) = 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have e := integerReturnTime (a := 2) (j := 0) (t := 2 * log 2) (by decide)
    (by norm_num; linarith) (by norm_num [scale]; linarith) (by norm_num [scale])
  norm_num at e
  exact e

example (t : ℝ) (h : 2 * log 2 < t) (h' : t ≤ 6 * log 2) : returnTime 2 t = 8 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have e := integerReturnTime (a := 2) (j := 1) (t := t) (by decide)
    (by norm_num; linarith) (by norm_num [scale]; linarith) (by norm_num [scale]; linarith)
  norm_num at e
  exact e

private def threeHalves : Base := ⟨3,2,by decide,by decide,by decide⟩

example : Band threeHalves.sigma 1 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  have h₁ := log_lt_log (by norm_num : 0 < (3:ℝ)^7)
    (by norm_num : (3:ℝ)^7 < (3/2:ℝ)^27)
  have h₂ := log_lt_log (by norm_num : 0 < (3/2:ℝ)^9)
    (by norm_num : (3/2:ℝ)^9 < (3:ℝ)^5)
  rw [log_pow, log_pow] at h₁ h₂
  norm_num [Band, cut, Base.sigma, Base.x, threeHalves] at *
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
