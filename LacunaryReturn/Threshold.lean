module

public import LacunaryReturn.Divisor

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter Topology

variable (G : Growth)

def cut (L : ℕ) : ℝ := (G.c * L + G.g) / (G.g:ℝ) ^ (L + 1)

theorem cut_diff (j : ℕ) :
    cut G j - cut G (j+1) = G.c^2 * (j + 1 : ℝ) / (G.g:ℝ)^(j+2) := by
  have hg := G.pos
  unfold cut Growth.c
  push_cast
  rw [pow_succ _ (j+1)]
  field_simp
  ring

theorem cut_anti : StrictAnti (cut G) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [← sub_pos, cut_diff]
  have hg := G.pos
  have hc := G.c_pos
  positivity

theorem cut_zero : Tendsto (cut G) atTop (𝓝 0) := by
  have hg := G.pos
  have hp := G.gt_one
  have hq : 1 / (G.g:ℝ) < 1 := (div_lt_one hg).2 hp
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hq
  have h' := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq
  have e : cut G = fun n : ℕ =>
      (G.c * (n ^ 1 * (1/(G.g:ℝ))^n) + G.g * (1/(G.g:ℝ))^n) / G.g := by
    ext n
    simp only [cut, div_pow, one_pow, pow_succ]
    field_simp
  rw [e]
  simpa using ((h.const_mul G.c).add (h'.const_mul (G.g:ℝ))).div_const G.g

@[simp] theorem cut_first : cut G 0 = 1 := by simp [cut, G.pos.ne']

def Band (σ : ℝ) (L : ℕ) : Prop := cut G (L + 1) ≤ σ ∧ σ ≤ cut G L

def switch (σ : ℝ) (L : ℕ) : ℝ := ((G.g:ℝ) ^ (L + 1) * σ - 1) / (L + 1 : ℝ)

def kappa (σ : ℝ) (L : ℕ) : ℝ := L + 1 / switch G σ L

theorem switch_eq (σ : ℝ) (L : ℕ) :
    (G.g:ℝ) ^ (L + 1) * σ = 1 + (L + 1 : ℝ) * switch G σ L := by
  rw [switch, mul_div_cancel₀ _ (by positivity)]
  ring

theorem switch_upper (L : ℕ) : switch G (cut G L) L = G.c := by
  have hg := G.pos
  unfold switch cut Growth.c
  field_simp
  ring

theorem switch_lower (L : ℕ) : switch G (cut G (L+1)) L = G.lo := by
  have hg := G.pos
  unfold switch cut Growth.lo Growth.c
  rw [pow_succ _ (L+1)]
  push_cast
  field_simp
  ring

theorem switch_mono (L : ℕ) : StrictMono (fun σ => switch G σ L) := by
  intro x y h
  dsimp only [switch]
  have hg := G.pos
  gcongr

variable {G} in
theorem band_iff {σ : ℝ} {L : ℕ} :
    Band G σ L ↔ G.lo ≤ switch G σ L ∧ switch G σ L ≤ G.c := by
  rw [← switch_lower G L, ← switch_upper G L]
  exact and_congr (switch_mono G L).le_iff_le.symm (switch_mono G L).le_iff_le.symm

variable {G} in
theorem Band.switch_pos {σ : ℝ} {L : ℕ} (hb : Band G σ L) : 0 < switch G σ L :=
  G.lo_pos.trans_le (band_iff.mp hb).1

theorem common_cut (L : ℕ) : kappa G (cut G (L+1)) L = kappa G (cut G (L+1)) (L+1) := by
  rw [kappa, kappa, switch_lower, switch_upper, G.inv_lo]
  push_cast
  ring

theorem integer_band : Band G 1 0 := by
  exact ⟨(cut_anti G (Nat.lt_succ_self 0)).le.trans_eq (cut_first G), (cut_first G).ge⟩

theorem integer_kappa : kappa G 1 0 = 1 / G.c := by
  have h := switch_upper G 0
  rw [cut_first] at h
  simp [kappa, h]

namespace Base
variable (p : Base)

def sigma : ℝ := log p.x / log p.a

theorem sigma_bounds : 0 < p.sigma ∧ p.sigma ≤ 1 := by
  have ha : 1 < (p.a : ℝ) := by exact_mod_cast p.ha
  have hb : 1 ≤ (p.b : ℝ) := by exact_mod_cast p.hb
  refine ⟨div_pos (log_pos p.hx) (log_pos ha), (div_le_one (log_pos ha)).2 ?_⟩
  exact log_le_log (by linarith [p.hx]) (div_le_self (by positivity) hb)

theorem exists_band : ∃ L, Band G p.sigma L := by
  classical
  have h : ∃ n, cut G (n + 1) ≤ p.sigma := by
    obtain ⟨n, hn⟩ := ((cut_zero G).eventually (gt_mem_nhds p.sigma_bounds.1)).exists
    exact ⟨n, (cut_anti G (Nat.lt_succ_self n)).le.trans hn.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => simpa using p.sigma_bounds.2
  | succ n => exact (not_le.mp (Nat.find_min h (m := n) (by omega))).le

theorem tail_level (j r : ℕ) :
    (G.g:ℝ) ^ (j + (r+1)) * log p.x = (G.g:ℝ) ^ (r+1) * p.sigma * scale G p.a j := by
  have ha : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  rw [scale, sigma, pow_add]
  field_simp

theorem phase {u : ℝ} (hu : log p.a ≤ u) :
    ∃ j, G.c * scale G p.a j ≤ (G.g:ℝ) * u ∧ u ≤ G.c * scale G p.a j := by
  have h : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  have hg := G.pos
  have hc := G.c_pos
  obtain ⟨j, hl, hh⟩ := exists_nat_pow_near (x := G.g * u / (G.c * log p.a))
    ((one_le_div (by positivity)).2 (by
      unfold Growth.c; linarith [mul_le_mul_of_nonneg_left hu hg.le])) G.gt_one
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity), pow_succ] at hh
  refine ⟨j, by unfold scale; linarith, ?_⟩
  apply le_of_mul_le_mul_left _ hg
  unfold scale
  linarith

theorem unbounded_scale (T : ℝ) : ∃ j, T ≤ scale G p.a j := by
  have h : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (T / log p.a) G.gt_one
  exact ⟨j, ((div_lt_iff₀ h).mp hj).le⟩

end Base
end LacunaryReturn
