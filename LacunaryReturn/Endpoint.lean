module

public import LacunaryReturn.Phase
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter Topology

/-- For a nonintegral base the parameter can never be a rational cut. -/
theorem Base.sigma_irrational (p : Base) (hb : 1 < p.b) : Irrational p.sigma := by
  rintro ⟨r, hr⟩
  have ha := p.ha
  have hd := r.den_pos
  have hx : 0 < p.x := by linarith [p.hx]
  have ha' : 1 < (p.a:ℝ) := by exact_mod_cast ha
  have he : p.sigma = (r.num.natAbs:ℝ) / r.den := by
    have h := congrArg (fun y : ℝ => |y|) hr.symm
    simpa [Rat.cast_def, abs_of_pos p.sigma_bounds.1, abs_div] using h
  unfold Base.sigma at he
  have hpow : p.x ^ r.den = (p.a:ℝ) ^ r.num.natAbs := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_pow, log_pow]
    linarith only [(div_eq_div_iff (log_pos ha').ne' (by positivity)).mp he]
  rw [Base.x, div_pow, div_eq_iff (by positivity)] at hpow
  have he' : p.a ^ r.den = p.a ^ r.num.natAbs * p.b ^ r.den := by exact_mod_cast hpow
  have hdvd : p.b ∣ p.a ^ r.den := by
    rw [he']
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
  have h₁ := (p.cop.pow_left r.den).symm.eq_one_of_dvd hdvd
  omega

variable {G : Growth} {p : Base} {L : ℕ}

theorem Base.switch_interior (hb : 1 < p.b) (h : Band G p.sigma L) :
    G.lo < switch G p.sigma L ∧ switch G p.sigma L < G.c := by
  have hn (j : ℕ) : cut G j ≠ p.sigma := by
    intro he
    apply p.sigma_irrational hb
    refine ⟨(((G.g:ℚ) - 1) * j + G.g) / (G.g:ℚ)^(j+1), ?_⟩
    rw [← he]
    simp [cut, Growth.c]
  rw [← switch_lower G L, ← switch_upper G L]
  exact ⟨switch_mono G L (h.1.lt_of_ne (hn _)),
    switch_mono G L (h.2.lt_of_ne (hn _).symm)⟩

/-- Multiplication of the phase by a power of g shifts the sequence. -/
theorem phase_shift (G : Growth) (p : Base) (n : ℕ) (v y : ℝ) :
    Tendsto (fun j => rate G p.x (v * (G.g:ℝ)^n * scale G p.a j)) atTop (𝓝 y) ↔
      Tendsto (fun j => rate G p.x (v * scale G p.a j)) atTop (𝓝 y) := by
  rw [← tendsto_add_atTop_iff_nat (f := fun j => rate G p.x (v * scale G p.a j)) n]
  have h (j : ℕ) : v * (G.g:ℝ)^n * scale G p.a j = v * scale G p.a (j+n) := by
    rw [scale, scale, pow_add]
    ring
  simp only [h]

/-- The left endpoint is evaluated on the preceding scale. -/
theorem fixedPhase_left (hb : Band G p.sigma L) :
    Tendsto (fun j => rate G p.x (G.lo * scale G p.a j)) atTop
      (𝓝 (if G.c ≤ switch G p.sigma L then (L : ℝ) + 1/G.c else (L : ℝ) + 1 + 1/G.c)) := by
  rw [← phase_shift G p 1, pow_one, G.lo_mul]
  exact fixedPhase p hb G.lo_lt le_rfl

/-- Every positive phase has a representative in the left-open, right-closed interval. -/
theorem geometricLimit (G : Growth) (p : Base) {v : ℝ} (hv : 0 < v) :
    ∃ y : ℝ, Tendsto (fun j => rate G p.x (v * scale G p.a j)) atTop (𝓝 y) := by
  obtain ⟨L,hb⟩ := p.exists_band G
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v/G.c) G.gt_one
  let w := v / (G.g:ℝ)^n
  have hg := G.pos
  have hw : 0 < w := by unfold w; positivity
  have hc : w ≤ G.c := (div_le_iff₀' (by positivity)).mpr ((div_lt_iff₀ G.c_pos).mp hn).le
  obtain ⟨k,hl,hh⟩ := exists_nat_pow_near ((one_le_div hw).2 hc) G.gt_one
  have hu : w * (G.g:ℝ)^k ≤ G.c := (le_div_iff₀' hw).mp hl
  have hu' : G.lo < w * (G.g:ℝ)^k := by
    rw [Growth.lo, div_lt_iff₀ hg, mul_assoc, ← pow_succ]
    exact (div_lt_iff₀' hw).mp hh
  have h := (phase_shift G p k w _).mp (fixedPhase p hb hu' hu)
  have h' := (phase_shift G p n w _).mpr h
  rw [show w * (G.g:ℝ)^n = v from div_mul_cancel₀ _ (by positivity)] at h'
  exact ⟨_,h'⟩

def phaseValue (G : Growth) (p : Base) (v : ℝ) : ℝ :=
  liminf (fun j => rate G p.x (v * scale G p.a j)) atTop

theorem phaseValue_limit (G : Growth) (p : Base) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun j => rate G p.x (v * scale G p.a j)) atTop (𝓝 (phaseValue G p v)) := by
  obtain ⟨y,hy⟩ := geometricLimit G p hv
  unfold phaseValue
  rwa [hy.liminf_eq]

theorem phasePeriodic (G : Growth) (p : Base) :
    Function.Periodic (fun t => phaseValue G p (exp t)) (log G.g) := by
  intro t
  have h := (phase_shift G p 1 (exp t) _).mpr (phaseValue_limit G p (exp_pos t))
  rw [pow_one] at h
  dsimp only
  rw [exp_add, exp_log G.pos]
  exact h.liminf_eq

theorem phaseValue_eq (hb : Band G p.sigma L) {v : ℝ} (hv : G.lo < v) (hv' : v ≤ G.c) :
    phaseValue G p v =
      if v ≤ switch G p.sigma L then (L : ℝ) + 1 / v else (L : ℝ) + 1 + 1 / v :=
  (fixedPhase p hb hv hv').liminf_eq

/-- The limit at the interior switch and its right-hand limit differ by one. -/
theorem phaseJump (hn : 1 < p.b) (hb : Band G p.sigma L) :
    phaseValue G p (switch G p.sigma L) = kappa G p.sigma L ∧
    Tendsto (phaseValue G p) (𝓝[>] (switch G p.sigma L)) (𝓝 (kappa G p.sigma L + 1)) := by
  obtain ⟨hl,hu⟩ := Base.switch_interior hn hb
  refine ⟨by rw [phaseValue_eq hb hl hu.le, ite_eq_left le_rfl]; rfl, ?_⟩
  have h : Tendsto (fun v : ℝ => (L : ℝ) + 1 + 1 / v) (𝓝[>] (switch G p.sigma L))
      (𝓝 ((L : ℝ) + 1 + 1 / switch G p.sigma L)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div
      (tendsto_id.mono_left nhdsWithin_le_nhds) hb.switch_pos.ne')
  rw [kappa, add_right_comm]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with v hv hv'
  have hgt : switch G p.sigma L < v := hv
  rw [phaseValue_eq hb (hl.trans hgt) (le_of_lt hv'), ite_eq_right hgt.not_ge]

/-- The integer-base jump lies across the common scale boundary. -/
theorem integerJump (G : Growth) {a : ℕ} (ha : 1 < a) :
    phaseValue G (integer a ha) G.lo = 1/G.c ∧
    Tendsto (phaseValue G (integer a ha)) (𝓝[>] G.lo) (𝓝 (1/G.c + 1)) := by
  have hb : Band G (integer a ha).sigma 0 := by rw [integer_sigma]; exact integer_band G
  have hs : switch G (integer a ha).sigma 0 = G.c := by
    rw [integer_sigma, ← cut_first G, switch_upper]
  have he := (fixedPhase_left hb).liminf_eq
  rw [hs, ite_eq_left le_rfl, Nat.cast_zero, zero_add] at he
  refine ⟨he, ?_⟩
  have h : Tendsto (fun v : ℝ => 1 / v) (𝓝[>] G.lo) (𝓝 (1 / G.lo)) :=
    tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) G.lo_pos.ne'
  rw [add_comm, ← G.inv_lo]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds G.lo_lt)] with v hv hv'
  have hu : v ≤ G.c := le_of_lt hv'
  rw [phaseValue_eq hb hv hu, hs, ite_eq_left hu, Nat.cast_zero, zero_add]

/-- The first band gives a linear formula for the ordinary exponent. -/
theorem firstBand (G : Growth) (p : Base) (hs : cut G 1 ≤ p.sigma) :
    limsup (ordinary G p.x) atTop = (G.g:ℝ) * p.sigma - 1 := by
  have hb : Band G p.sigma 0 := ⟨hs,by rw [cut_first]; exact p.sigma_bounds.2⟩
  rw [(exactExponents p hb).2.2.1, kappa, Nat.cast_zero, zero_add, one_div_one_div]
  simp [switch]

/-- The next integer step starts strictly beyond the current scale's right endpoint. -/
theorem integerNext (G : Growth) {a j : ℕ} (ha : 1 < a) {t : ℝ}
    (hlo : G.c * scale G a j < t) (hhi : t ≤ G.c * scale G a (j+1)) :
    returnTime G a t = (a ^ (G.g ^ j)) ^ G.g := by
  have hp : 0 < log a := log_pos (by exact_mod_cast ha)
  have hs : log a ≤ scale G a j :=
    le_mul_of_one_le_left hp.le (one_le_pow₀ G.gt_one.le)
  have ht := (hs.trans (le_mul_of_one_le_left (scale_pos G ha j).le G.c_ge)).trans_lt hlo
  rw [← pow_mul, ← pow_succ]
  exact integerReturnTime G ha ht (by
    rw [scale_succ]; linarith only [mul_lt_mul_of_pos_left hlo G.pos]) hhi

end LacunaryReturn
