module

public import LacunaryReturn.Main

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter Topology

variable {G : Growth}

/-- The least valid cost on a geometric sequence of precisions.
The lower estimate only needs the same number of coordinates just to the left. -/
private theorem cost_limit (p : Base) (r : ℕ) {v w₀ : ℝ} (hw₀ : G.lo ≤ w₀)
    (hv : w₀ < v) (hv' : v ≤ G.c)
    (tail : ∀ j, scale G p.a j + (r + 1 : ℝ) * (v * scale G p.a j) ≤ (G.g:ℝ) ^ (j + (r+1)) * log p.x)
    (prev : ∀ j, ∀ w : ℝ, w₀ ≤ w → ∀ k < r,
      (G.g:ℝ) ^ (j + (k+1)) * log p.x ≤ scale G p.a j + (k + 1 : ℝ) * (w * scale G p.a j)) :
    Tendsto (fun j => rate G p.x (v * scale G p.a j)) atTop (𝓝 (r + 1 / v)) := by
  have hp : 0 < v := G.lo_pos.trans_le (hw₀.trans hv.le)
  have hg : Tendsto (scale G p.a) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt G.gt_one).atTop_mul_const
      (log_pos (by exact_mod_cast p.ha : 1 < (p.a : ℝ)))
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcut : (a*v - 1 + v/2) / (r + 1/2 : ℝ) < v := by
      rw [div_lt_iff₀ (by positivity)]
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp] at ha
      linarith
    obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hv hcut)
    obtain ⟨hw₁,hw₂⟩ := max_lt_iff.mp hw
    rw [div_lt_iff₀ (by positivity)] at hw₂
    have hwpos : 0 < w := G.lo_pos.trans_le (hw₀.trans hw₁.le)
    let δ := (v-w)/w
    have hδ : 0 < δ := div_pos (by linarith) hwpos
    have hd : δ * w = v-w := div_mul_cancel₀ _ hwpos.ne'
    obtain ⟨B,hB⟩ := Base.prefix_estimates (p.prefixBound G) r hδ
    filter_upwards [hg.eventually (eventually_ge_atTop B),
      (hg.const_mul_atTop hp).eventually (eventually_gt_atTop (log p.a))] with j hj ht
    have hH := scale_pos G p.ha j
    let u := w * scale G p.a j
    have hu : 0 < u := mul_pos hwpos hH
    have he : (1+δ)*u = v * scale G p.a j := by unfold u; rw [← mul_assoc]; congr 1; linarith
    have hlo : G.c * scale G p.a j ≤ (G.g:ℝ) * u := by
      exact G.lo_iff.mp (mul_le_mul_of_nonneg_right (hw₀.trans hw₁.le) hH.le)
    have hhi : u ≤ G.c * scale G p.a j := mul_le_mul_of_nonneg_right (hw'.le.trans hv') hH.le
    have hx : log p.a < (1+δ)*u := he.symm ▸ ht
    have hl := Base.lower hδ hu hx hlo (prev j w hw₁.le)
      (fun k hk n hn hdiv => hB j hj k (by omega) n u hn hdiv hlo hhi)
      (p.returns G ((1+δ)*u))
    rw [he] at hl
    have hw₃ : a * v < 1 + r*w - δ*w/2 := by linarith
    rw [rate, lt_div_iff₀ (mul_pos hp hH)]
    unfold u at hl
    linarith only [mul_lt_mul_of_pos_right hw₃ hH, hl]
  · intro b hb
    filter_upwards with j
    have hH := scale_pos G p.ha j
    have ht := mul_pos hp hH
    obtain ⟨q,hq,hq'⟩ := p.upper_exact G ht.le (tail j)
    have hr := log_le_log (show (0:ℝ) < returnTime G p.x (v * scale G p.a j) by
      exact_mod_cast (p.returns G _).1)
      (show (returnTime G p.x (v * scale G p.a j) : ℝ) ≤ q by exact_mod_cast returnTime_le hq)
    refine lt_of_le_of_lt ?_ hb
    rw [rate, div_le_iff₀ ht, add_mul, ← mul_assoc (1/v) v, one_div_mul_cancel hp.ne']
    linarith

/-- Geometric subsequences, including the switching phase itself.
The left endpoint (g-1)/g is the previous scale's right endpoint g-1. -/
theorem fixedPhase (p : Base) {L : ℕ} (hb : Band G p.sigma L)
    {v : ℝ} (hv : G.lo < v) (hv' : v ≤ G.c) :
    Tendsto (fun j => rate G p.x (v * scale G p.a j)) atTop
      (𝓝 (if v ≤ switch G p.sigma L then (L : ℝ) + 1 / v else (L : ℝ) + 1 + 1 / v)) := by
  have hlo (j : ℕ) (w : ℝ) (hw : G.lo ≤ w) : G.c * scale G p.a j ≤ (G.g:ℝ) * (w * scale G p.a j) := by
    exact G.lo_iff.mp (mul_le_mul_of_nonneg_right hw (scale_pos G p.ha j).le)
  split
  next h =>
    refine cost_limit p L le_rfl hv hv' (fun j => ?_)
      (fun j w hw _ hk => Base.level_before hb (hlo j w hw) hk)
    rw [p.level_at]
    have ht := scale_pos G p.ha j
    gcongr
  next h =>
    have hw := (band_iff.mp hb).1
    have tail := fun j => Base.level_after (j := j) hb
      (mul_le_mul_of_nonneg_right hv' (scale_pos G p.ha j).le)
    rw [← Nat.cast_add_one]
    refine cost_limit p (L+1) hw (lt_of_not_ge h) hv' tail ?_
    intro j w hle k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
    · exact Base.level_before hb (hlo j w (hw.trans hle)) hk
    · rw [p.level_at]
      have ht := scale_pos G p.ha j
      gcongr

end LacunaryReturn
