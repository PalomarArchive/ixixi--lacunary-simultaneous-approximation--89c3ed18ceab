module

public import LacunaryReturn.Divisor

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter Topology

def cut (L : ℕ) : ℝ := (2 * L + 3) / 3 ^ (L + 1)

theorem cut_anti : StrictAnti cut := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold cut
  rw [pow_succ _ (n+1)]
  push_cast
  field_simp
  linarith

theorem cut_zero : Tendsto cut atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  have e : cut = fun n : ℕ => (2 * (n ^ 1 * (1/3:ℝ)^n) + 3 * (1/3:ℝ)^n) / 3 := by
    ext n
    simp only [cut, div_pow, one_pow, pow_succ]
    field_simp
  rw [e]
  simpa using ((h.const_mul 2).add (g.const_mul 3)).div_const 3

def Band (σ : ℝ) (L : ℕ) : Prop := cut (L + 1) ≤ σ ∧ σ ≤ cut L

def switch (σ : ℝ) (L : ℕ) : ℝ := (3 ^ (L + 1) * σ - 1) / (L + 1 : ℝ)

def kappa (σ : ℝ) (L : ℕ) : ℝ := L + 1 / switch σ L

theorem band_iff {σ : ℝ} {L : ℕ} : Band σ L ↔ 2/3 ≤ switch σ L ∧ switch σ L ≤ 2 := by
  unfold Band cut switch
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), pow_succ _ (L+1)]
  push_cast
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem switch_eq (σ : ℝ) (L : ℕ) :
    3 ^ (L + 1) * σ = 1 + (L + 1 : ℝ) * switch σ L := by
  rw [switch, mul_div_cancel₀ _ (by positivity)]
  ring

theorem common_cut (L : ℕ) : kappa (cut (L+1)) L = kappa (cut (L+1)) (L+1) := by
  have h₁ : switch (cut (L+1)) L = 2/3 := by
    unfold switch cut
    rw [pow_succ _ (L+1)]
    push_cast
    field_simp
    ring
  have h₂ : switch (cut (L+1)) (L+1) = 2 := by
    unfold switch cut
    push_cast
    field_simp
    ring
  rw [kappa, kappa, h₁, h₂]
  push_cast
  ring

namespace Base
variable (p : Base)

def sigma : ℝ := log p.x / log p.a

theorem sigma_bounds : 0 < p.sigma ∧ p.sigma ≤ 1 := by
  have ha : 1 < (p.a : ℝ) := by exact_mod_cast p.ha
  have hb : 1 ≤ (p.b : ℝ) := by exact_mod_cast p.hb
  refine ⟨div_pos (log_pos p.hx) (log_pos ha), (div_le_one (log_pos ha)).2 ?_⟩
  exact log_le_log (by linarith [p.hx]) (div_le_self (by positivity) hb)

theorem exists_band : ∃ L, Band p.sigma L := by
  classical
  have h : ∃ n, cut (n + 1) ≤ p.sigma := by
    obtain ⟨n, hn⟩ := (cut_zero.eventually (gt_mem_nhds p.sigma_bounds.1)).exists
    exact ⟨n, (cut_anti (Nat.lt_succ_self n)).le.trans hn.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => simpa [cut] using p.sigma_bounds.2
  | succ n => exact (not_le.mp (Nat.find_min h (m := n) (by omega))).le

theorem tail_level (j r : ℕ) :
    3 ^ (j + (r+1)) * log p.x = 3 ^ (r+1) * p.sigma * scale p.a j := by
  have ha : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  rw [scale, sigma, pow_add]
  field_simp

theorem phase {u : ℝ} (hu : log p.a ≤ u) :
    ∃ j, 2 * scale p.a j ≤ 3 * u ∧ u ≤ 2 * scale p.a j := by
  have h : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  obtain ⟨j, hl, hh⟩ := exists_nat_pow_near (x := 3 * u / (2 * log p.a))
    ((one_le_div (by positivity)).2 (by linarith)) (by norm_num : (1:ℝ) < 3)
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity), pow_succ] at hh
  exact ⟨j, by unfold scale; linarith, by unfold scale; linarith⟩

theorem unbounded_scale (T : ℝ) : ∃ j, T ≤ scale p.a j := by
  have h : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (T / log p.a) (by norm_num : (1:ℝ) < 3)
  exact ⟨j, ((div_lt_iff₀ h).mp hj).le⟩

end Base
end LacunaryReturn
