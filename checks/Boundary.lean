module

import LacunaryReturn

open LacunaryReturn Real

private def three : Growth := ⟨3, by decide⟩
private def two : Growth := ⟨2, by decide⟩

example : returnTime three 2 (2 * log 2) = 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have e := integerReturnTime three (a := 2) (j := 0) (t := 2 * log 2) (by decide)
    (by norm_num; linarith) (by norm_num [scale, three, Growth.c]; linarith) (by norm_num [scale, three, Growth.c])
  norm_num [three] at e
  exact e

example (t : ℝ) (h : 2 * log 2 < t) (h' : t ≤ 6 * log 2) : returnTime three 2 t = 8 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have e := integerReturnTime three (a := 2) (j := 1) (t := t) (by decide)
    (by norm_num; linarith) (by norm_num [scale, three, Growth.c]; linarith) (by norm_num [scale, three, Growth.c]; linarith)
  norm_num [three] at e
  exact e

private def threeHalves : Base := ⟨3,2,by decide,by decide,by decide⟩

private theorem threeHalves_phase :
    2/3 < switch three threeHalves.sigma 1 ∧ switch three threeHalves.sigma 1 < 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  have h₁ := log_lt_log (by norm_num : 0 < (3:ℝ)^7)
    (by norm_num : (3:ℝ)^7 < (3/2:ℝ)^27)
  have h₂ := log_lt_log (by norm_num : 0 < (3/2:ℝ)^9)
    (by norm_num : (3/2:ℝ)^9 < (3:ℝ)^5)
  rw [log_pow, log_pow] at h₁ h₂
  norm_num [three, switch, Base.sigma, Base.x, threeHalves] at *
  constructor <;> field_simp <;> linarith

private theorem threeHalves_band : Band three threeHalves.sigma 1 :=
  band_iff.mpr ⟨by simpa [Growth.lo, Growth.c, three, show (3:ℝ)-1 = 2 by norm_num] using threeHalves_phase.1.le,
    by simpa [Growth.c, three, show (3:ℝ)-1 = 2 by norm_num] using threeHalves_phase.2.le⟩

open Filter Topology

-- At an integer-base switch the right endpoint is on the lower branch.
example : Tendsto (fun j => rate three 2 (2 * scale three 2 j)) atTop (𝓝 (1/2)) := by
  have hs : (integer 2 (by decide)).sigma = 1 := by
    rw [Base.sigma, integer_x]
    exact div_self (log_pos (by norm_num : (1:ℝ) < (↑(2:ℕ):ℝ))).ne'
  have hb : Band three (integer 2 (by decide)).sigma 0 := by rw [hs]; exact integer_band three
  have h := fixedPhase _ hb (v := 2) (by norm_num [Growth.lo, Growth.c, three]) (by norm_num [Growth.c, three])
  rw [integer_x, hs] at h
  norm_num [integer, switch, three] at h
  exact h

-- For x = 3/2 the phase lies strictly inside the scale interval.
example : Tendsto (fun j => rate three threeHalves.x (switch three threeHalves.sigma 1 * scale three 3 j))
    atTop (𝓝 (kappa three threeHalves.sigma 1)) := by
  have h := fixedPhase threeHalves threeHalves_band (v := switch three threeHalves.sigma 1)
    (by simpa [Growth.lo, Growth.c, three, show (3:ℝ)-1 = 2 by norm_num] using threeHalves_phase.1)
    (band_iff.mp threeHalves_band).2
  simp only [le_refl, ite_true] at h
  exact h

-- The end of that same scale is on the upper branch.
example : Tendsto (fun j => rate three threeHalves.x (2 * scale three 3 j)) atTop (𝓝 (5/2)) := by
  have h := fixedPhase threeHalves threeHalves_band (v := 2) (by norm_num [Growth.lo, Growth.c, three]) (by norm_num [Growth.c, three])
  norm_num [not_le.mpr threeHalves_phase.2] at h
  exact h

-- Binary exponents. There is no t > log a at j = 0, so the first step is j = 1.
example (t : ℝ) (h : log 2 < t) (h' : t ≤ 2 * log 2) : returnTime two 2 t = 4 := by
  have e := integerReturnTime two (a := 2) (j := 1) (t := t) (by decide)
    (by norm_num; exact h) (by norm_num [scale, two, Growth.c]; linarith)
    (by norm_num [scale, two, Growth.c]; exact h')
  norm_num [two] at e
  exact e

example : liminf (rate two 2) atTop = 1 ∧ limsup (rate two 2) atTop = 2 := by
  simpa [two, Growth.c, show (2:ℝ)-1 = 1 by norm_num] using integerLimits two (a := 2) (by decide)

example : limsup (ordinary two 2) atTop = 1 ∧ liminf (uniformRate two 2) atTop = 1 / 2 := by
  simpa [two, Growth.c, show (2:ℝ)-1 = 1 by norm_num] using integerExponents two (a := 2) (by decide)

-- Both closed bands yield the same value at a synthetic common endpoint.
example : kappa two (3/4) 0 = kappa two (3/4) 1 := by
  have h := common_cut two 0
  norm_num [cut, two, Growth.c] at h ⊢
  exact h

-- A larger ratio exercises the natural and real casts in both inequalities.
example : returnTime ⟨5, by decide⟩ 2 (4 * log 2) = 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have e := integerReturnTime ⟨5, by decide⟩ (a := 2) (j := 0) (t := 4 * log 2) (by decide)
    (by norm_num; linarith) (by norm_num [scale, Growth.c]; linarith)
    (by norm_num [scale, Growth.c])
  norm_num at e
  exact e

-- At v = 1/2 in the binary case, the phase round trip gives the value
-- of v = 1 on the preceding scale.
example : Tendsto (fun j => rate two 2 (1/2 * scale two 2 j)) atTop (𝓝 1) := by
  have hb : Band two (integer 2 (by decide)).sigma 0 := by
    rw [integer_sigma]; exact integer_band two
  have h := fixedPhase_left hb
  rw [integer_x, integer_sigma] at h
  norm_num [two, Growth.lo, Growth.c, switch] at h
  exact h

example : MapClusterPt (3/2) atTop (rate two 2) := by
  have hb : Band two (integer 2 (by decide)).sigma 0 := by
    rw [integer_sigma]; exact integer_band two
  have h := clusterInterval _ hb (3/2)
  rw [integer_x, integer_sigma, integer_kappa] at h
  exact h.mpr (by norm_num [Set.mem_Icc, Growth.c, two])

example {p : Base} (h : 5/9 ≤ p.sigma) :
    limsup (ordinary three p.x) atTop = 3 * p.sigma - 1 := by
  have hs : cut three 1 ≤ p.sigma := by norm_num [cut, three, Growth.c]; exact h
  simpa [three] using firstBand three p hs
