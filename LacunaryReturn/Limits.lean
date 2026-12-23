module

public import LacunaryReturn.Profile

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter

def rate (x t : ℝ) := log (returnTime x t) / t

theorem kappa_pos {σ : ℝ} {L : ℕ} (hb : Band σ L) : 0 < kappa σ L := by
  have h : 0 < switch σ L := by linarith [(band_iff.mp hb).1]
  unfold kappa
  positivity

private theorem small_loss {a b : ℝ} (h : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ a * (1 + δ) + δ / 2 ≤ b := by
  let δ := (b - a) / (|a| + 1)
  have hδ : 0 < δ := by unfold δ; exact div_pos (by linarith) (by positivity)
  have e : δ * (|a| + 1) = b - a := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ, hδ, by linarith [mul_le_mul_of_nonneg_left (le_abs_self a) hδ.le]⟩

namespace Base
variable {p : Base} {L : ℕ}

theorem large_switch (hb : Band p.sigma L) (T : ℝ) :
    ∃ j, let u := switch p.sigma L * scale p.a j
         T ≤ u ∧ 2 * scale p.a j ≤ 3 * u ∧ u ≤ 2 * scale p.a j := by
  obtain ⟨hw,hw'⟩ := band_iff.mp hb
  obtain ⟨j,hj⟩ := p.unbounded_scale (T / switch p.sigma L)
  have hp := (scale_pos p.ha j).le
  refine ⟨j, ?_, ?_, mul_le_mul_of_nonneg_right hw' hp⟩
  · exact (div_le_iff₀' (by linarith : 0 < switch p.sigma L)).mp hj
  · linarith [mul_le_mul_of_nonneg_right hw hp]

private theorem rate_upper {q : ℕ} {t a b : ℝ}
    (ht : 0 < t) (h : Returns p.x t q) (hq : log q ≤ a * (t + 1))
    (hab : a < b) (ht' : a / (b-a) ≤ t) : rate p.x t ≤ b := by
  have hr := log_le_log (show (0:ℝ) < returnTime p.x t by exact_mod_cast (p.returns t).1)
    (show (returnTime p.x t : ℝ) ≤ q by exact_mod_cast returnTime_le h)
  exact (div_le_iff₀ ht).2 (by linarith [(div_le_iff₀ (by linarith : 0 < b-a)).mp ht'])

theorem eventually_upper (hb : Band p.sigma L) {b : ℝ} (hb' : kappa p.sigma L + 1 < b) :
    ∀ᶠ t : ℝ in atTop, rate p.x t ≤ b := by
  let a := kappa p.sigma L + 1
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (log p.a),
    eventually_ge_atTop (a / (b-a))] with t ht ht' ht''
  obtain ⟨j,hl,hh⟩ := p.phase (show log p.a ≤ t + 1 by linarith)
  obtain ⟨q,hq,hq',_⟩ := upper_profile hb (by linarith) hl hh
  rw [add_sub_cancel_right] at hq
  exact rate_upper ht hq hq' hb' ht''

theorem frequently_upper (hb : Band p.sigma L) {b : ℝ} (hb' : kappa p.sigma L < b) :
    ∃ᶠ t : ℝ in atTop, rate p.x t ≤ b := by
  rw [frequently_atTop]
  intro T
  let a := kappa p.sigma L
  obtain ⟨j,hj,hl,hh⟩ := large_switch hb (max (max T 1) (a / (b-a)) + 1)
  rw [← le_sub_iff_add_le, max_le_iff, max_le_iff] at hj
  obtain ⟨q,hq,_,h⟩ := upper_profile hb (by linarith) hl hh
  have hq' := h rfl
  refine ⟨_, hj.1.1, rate_upper (by linarith) hq ?_ hb' hj.2⟩
  rwa [sub_add_cancel]

private theorem rate_lower {u a b δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hab : a * (1 + δ) + δ / 2 ≤ b)
    (h : b * u ≤ log (returnTime p.x ((1+δ)*u)) + δ / 2 * u) :
    a ≤ rate p.x ((1+δ)*u) := by
  exact (le_div_iff₀ (by positivity)).2 (by linarith [mul_le_mul_of_nonneg_right hab hu.le])

theorem eventually_lower (he : FiniteEstimate p) (hb : Band p.sigma L)
    {a : ℝ} (ha : a < kappa p.sigma L) :
    ∀ᶠ t : ℝ in atTop, a ≤ rate p.x t := by
  obtain ⟨δ,hδ,h⟩ := small_loss ha
  obtain ⟨B,hB⟩ := lower_profile he hb hδ
  filter_upwards [eventually_ge_atTop ((1+δ)*max B (log p.a))] with t ht
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, t = (1+δ)*u :=
    ⟨t / (1+δ), (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (le_of_mul_le_mul_left ht (by positivity))
  obtain ⟨j,hl,hh⟩ := p.phase h₂
  exact rate_lower (by linarith [scale_pos p.ha j]) hδ h (hB j u h₁ hl hh _ (p.returns _)).1

theorem frequently_lower (he : FiniteEstimate p) (hb : Band p.sigma L)
    {a : ℝ} (ha : a < kappa p.sigma L + 1) :
    ∃ᶠ t : ℝ in atTop, a ≤ rate p.x t := by
  obtain ⟨δ,hδ,h⟩ := small_loss ha
  obtain ⟨B,hB⟩ := lower_profile he hb hδ
  rw [frequently_atTop]
  intro T
  obtain ⟨j,hj,hl,hh⟩ := large_switch hb (max B T)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  have hu : 0 < switch p.sigma L * scale p.a j := by linarith [scale_pos p.ha j]
  exact ⟨_, by linarith [mul_pos hδ hu], rate_lower hu hδ h ((hB j _ h₁ hl hh _ (p.returns _)).2 rfl)⟩

/-- (RT2) for a specified band, including either choice at a common cut. -/
theorem returnLimits (he : FiniteEstimate p) (hb : Band p.sigma L) :
    liminf (rate p.x) atTop = kappa p.sigma L ∧
    limsup (rate p.x) atTop = kappa p.sigma L + 1 := by
  have lo := isBoundedUnder_of_eventually_ge (eventually_lower he hb (kappa_pos hb))
  have hi := isBoundedUnder_of_eventually_le
    (eventually_upper hb (lt_add_one (kappa p.sigma L + 1)))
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

theorem unitGap (he : FiniteEstimate p) :
    limsup (rate p.x) atTop - liminf (rate p.x) atTop = 1 := by
  obtain ⟨L,hb⟩ := p.exists_band
  obtain ⟨hl,hu⟩ := returnLimits he hb
  rw [hl, hu]; ring

end Base

theorem integerLimits {a : ℕ} (ha : 1 < a) :
    liminf (rate a) atTop = 1 / 2 ∧ limsup (rate a) atTop = 3 / 2 := by
  have hs : (integer a ha).sigma = 1 := by
    rw [Base.sigma, integer_x]
    exact div_self (log_pos (by exact_mod_cast ha : 1 < (a : ℝ))).ne'
  have hb : Band (integer a ha).sigma 0 := by rw [hs]; norm_num [Band, cut]
  have h := Base.returnLimits (integerEstimate ha) hb
  rw [integer_x, hs] at h
  norm_num [kappa, switch] at h ⊢
  exact h

end LacunaryReturn
