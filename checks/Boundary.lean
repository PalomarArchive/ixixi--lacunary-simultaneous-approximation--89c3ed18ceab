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

private theorem threeHalves_phase :
    2/3 < switch threeHalves.sigma 1 ∧ switch threeHalves.sigma 1 < 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  have h₁ := log_lt_log (by norm_num : 0 < (3:ℝ)^7)
    (by norm_num : (3:ℝ)^7 < (3/2:ℝ)^27)
  have h₂ := log_lt_log (by norm_num : 0 < (3/2:ℝ)^9)
    (by norm_num : (3/2:ℝ)^9 < (3:ℝ)^5)
  rw [log_pow, log_pow] at h₁ h₂
  norm_num [switch, Base.sigma, Base.x, threeHalves] at *
  constructor <;> field_simp <;> linarith

private theorem threeHalves_band : Band threeHalves.sigma 1 :=
  band_iff.mpr ⟨threeHalves_phase.1.le, threeHalves_phase.2.le⟩

open Filter Topology

-- At an integer-base switch the right endpoint is on the lower branch.
example : Tendsto (fun j => rate 2 (2 * scale 2 j)) atTop (𝓝 (1/2)) := by
  have hs : (integer 2 (by decide)).sigma = 1 := by
    rw [Base.sigma, integer_x]
    exact div_self (log_pos (by norm_num : (1:ℝ) < (↑(2:ℕ):ℝ))).ne'
  have hb : Band (integer 2 (by decide)).sigma 0 := by rw [hs]; norm_num [Band, cut]
  have h := fixedPhase _ hb (v := 2) (by norm_num) le_rfl
  rw [integer_x, hs] at h
  norm_num [integer, switch] at h
  exact h

-- For x = 3/2 the phase lies strictly inside the scale interval.
example : Tendsto (fun j => rate threeHalves.x (switch threeHalves.sigma 1 * scale 3 j))
    atTop (𝓝 (kappa threeHalves.sigma 1)) := by
  have h := fixedPhase threeHalves threeHalves_band threeHalves_phase.1 threeHalves_phase.2.le
  simp only [le_refl, ite_true] at h
  exact h

-- The end of that same scale is on the upper branch.
example : Tendsto (fun j => rate threeHalves.x (2 * scale 3 j)) atTop (𝓝 (5/2)) := by
  have h := fixedPhase threeHalves threeHalves_band (v := 2) (by norm_num) le_rfl
  norm_num [not_le.mpr threeHalves_phase.2] at h
  exact h
