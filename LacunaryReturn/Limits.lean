module

public import LacunaryReturn.Profile

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter

variable (G : Growth)

def rate (x t : ℝ) := log (returnTime G x t) / t

variable {G} in
theorem kappa_pos {σ : ℝ} {L : ℕ} (hb : Band G σ L) : 0 < kappa G σ L := by
  have h : 0 < switch G σ L := hb.switch_pos
  unfold kappa
  positivity

private theorem small_loss {a b : ℝ} (h : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ a * (1 + δ) + δ / 2 ≤ b := by
  let δ := (b - a) / (|a| + 1)
  have hδ : 0 < δ := by unfold δ; exact div_pos (by linarith) (by positivity)
  have e : δ * (|a| + 1) = b - a := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ, hδ, by linarith [mul_le_mul_of_nonneg_left (le_abs_self a) hδ.le]⟩

namespace Base
variable {G} {p : Base} {L : ℕ}

theorem large_switch (hb : Band G p.sigma L) (T : ℝ) :
    ∃ j, let u := switch G p.sigma L * scale G p.a j
         T ≤ u ∧ G.c * scale G p.a j ≤ (G.g:ℝ) * u ∧ u ≤ G.c * scale G p.a j := by
  obtain ⟨hw,hw'⟩ := band_iff.mp hb
  obtain ⟨j,hj⟩ := p.unbounded_scale G (T / switch G p.sigma L)
  have hp := (scale_pos G p.ha j).le
  refine ⟨j, ?_, ?_, mul_le_mul_of_nonneg_right hw' hp⟩
  · exact (div_le_iff₀' hb.switch_pos).mp hj
  · exact G.lo_iff.mp (mul_le_mul_of_nonneg_right hw hp)

private theorem rate_upper {q : ℕ} {t b : ℝ}
    (ht : 0 < t) (h : Returns G p.x t q) (hq : log q ≤ b * t) : rate G p.x t ≤ b := by
  have hr := log_le_log (show (0:ℝ) < returnTime G p.x t by exact_mod_cast (p.returns G t).1)
    (show (returnTime G p.x t : ℝ) ≤ q by exact_mod_cast returnTime_le h)
  exact (div_le_iff₀ ht).2 (hr.trans hq)

theorem eventually_upper (hb : Band G p.sigma L) {b : ℝ} (hb' : kappa G p.sigma L + 1 < b) :
    ∀ᶠ t : ℝ in atTop, rate G p.x t ≤ b := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (log p.a)] with t ht ht'
  obtain ⟨j,hl,hh⟩ := p.phase G ht'
  obtain ⟨q,hq,hq',_⟩ := upper_profile hb ht.le hl hh
  exact (rate_upper ht hq hq').trans hb'.le

theorem frequently_upper (hb : Band G p.sigma L) {b : ℝ} (hb' : kappa G p.sigma L < b) :
    ∃ᶠ t : ℝ in atTop, rate G p.x t ≤ b := by
  rw [frequently_atTop]
  intro T
  obtain ⟨j,hj,hl,hh⟩ := large_switch hb T
  have hu := mul_pos hb.switch_pos (scale_pos G p.ha j)
  obtain ⟨q,hq,_,h⟩ := upper_profile hb hu.le hl hh
  exact ⟨_, hj, (rate_upper hu hq (h rfl)).trans hb'.le⟩

private theorem rate_lower {u a b δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hab : a * (1 + δ) + δ / 2 ≤ b)
    (h : b * u ≤ log (returnTime G p.x ((1+δ)*u)) + δ / 2 * u) :
    a ≤ rate G p.x ((1+δ)*u) := by
  exact (le_div_iff₀ (by positivity)).2 (by linarith [mul_le_mul_of_nonneg_right hab hu.le])

theorem eventually_lower (he : FiniteEstimate G p) (hb : Band G p.sigma L)
    {a : ℝ} (ha : a < kappa G p.sigma L) :
    ∀ᶠ t : ℝ in atTop, a ≤ rate G p.x t := by
  obtain ⟨δ,hδ,h⟩ := small_loss ha
  obtain ⟨B,hB⟩ := lower_profile he hb hδ
  filter_upwards [eventually_ge_atTop ((1+δ)*max B (log p.a))] with t ht
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, t = (1+δ)*u :=
    ⟨t / (1+δ), (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (le_of_mul_le_mul_left ht (by positivity))
  obtain ⟨j,hl,hh⟩ := p.phase G h₂
  exact rate_lower (G.left_pos (scale_pos G p.ha j) hl) hδ h (hB j u h₁ hl hh _ (p.returns G _)).1

theorem frequently_lower (he : FiniteEstimate G p) (hb : Band G p.sigma L)
    {a : ℝ} (ha : a < kappa G p.sigma L + 1) :
    ∃ᶠ t : ℝ in atTop, a ≤ rate G p.x t := by
  obtain ⟨δ,hδ,h⟩ := small_loss ha
  obtain ⟨B,hB⟩ := lower_profile he hb hδ
  rw [frequently_atTop]
  intro T
  obtain ⟨j,hj,hl,hh⟩ := large_switch hb (max B T)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  have hu : 0 < switch G p.sigma L * scale G p.a j := mul_pos hb.switch_pos (scale_pos G p.ha j)
  exact ⟨_, by linarith [mul_pos hδ hu], rate_lower hu hδ h ((hB j _ h₁ hl hh _ (p.returns G _)).2 rfl)⟩

/-- (RT2) for a specified band, including either choice at a common cut. -/
theorem returnLimits (he : FiniteEstimate G p) (hb : Band G p.sigma L) :
    liminf (rate G p.x) atTop = kappa G p.sigma L ∧
    limsup (rate G p.x) atTop = kappa G p.sigma L + 1 := by
  have lo := isBoundedUnder_of_eventually_ge (eventually_lower he hb (kappa_pos hb))
  have hi := isBoundedUnder_of_eventually_le
    (eventually_upper hb (lt_add_one (kappa G p.sigma L + 1)))
  exact ⟨le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun _ h =>
      liminf_le_of_frequently_le (frequently_upper hb h) lo)
    (le_of_forall_lt_imp_le_of_dense fun _ h =>
      le_liminf_of_le hi.isCoboundedUnder_ge (eventually_lower he hb h)),
    le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun _ h =>
      limsup_le_of_le lo.isCoboundedUnder_le (eventually_upper hb h))
    (le_of_forall_lt_imp_le_of_dense fun _ h =>
      le_limsup_of_frequently_le (frequently_lower he hb h) hi)⟩

theorem unitGap (he : FiniteEstimate G p) :
    limsup (rate G p.x) atTop - liminf (rate G p.x) atTop = 1 := by
  obtain ⟨L,hb⟩ := p.exists_band G
  obtain ⟨hl,hu⟩ := returnLimits he hb
  rw [hl, hu]; ring

end Base

theorem integer_sigma {a : ℕ} (ha : 1 < a) : (integer a ha).sigma = 1 := by
  rw [Base.sigma, integer_x]
  exact div_self (log_pos (by exact_mod_cast ha : 1 < (a : ℝ))).ne'

theorem integerLimits {a : ℕ} (ha : 1 < a) :
    liminf (rate G a) atTop = 1 / G.c ∧ limsup (rate G a) atTop = (G.g:ℝ) / G.c := by
  have hb : Band G (integer a ha).sigma 0 := by rw [integer_sigma]; exact integer_band G
  have h := Base.returnLimits (integerEstimate G ha) hb
  rw [integer_x, integer_sigma, integer_kappa] at h
  have he : (G.g:ℝ) / G.c = 1/G.c + 1 := by
    rw [div_eq_iff G.c_pos.ne', add_mul, one_div_mul_cancel G.c_pos.ne', Growth.c]
    ring
  rwa [he]

end LacunaryReturn
