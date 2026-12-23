module

public import LacunaryReturn.Inverse

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter

private theorem approach_pos {a b : ℝ} (ha : 0 < a) (h : ∀ c, 0 < c → c < a → c ≤ b) :
    a ≤ b := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt ha hc)
  exact ((lt_of_le_of_lt (le_max_right _ _) hd).le).trans
    (h d (lt_of_le_of_lt (le_max_left _ _) hd) hd')

namespace Base
variable {G : Growth} {p : Base} {L : ℕ}

theorem ordinaryLimit (he : FiniteEstimate G p) (hb : Band G p.sigma L) :
    limsup (ordinary G p.x) atTop = 1 / kappa G p.sigma L := by
  have hk := kappa_pos hb
  have hp : 0 < 1 / kappa G p.sigma L := by positivity
  have upper : ∀ b : ℝ, 1 / kappa G p.sigma L < b → ∀ᶠ q : ℕ in atTop, ordinary G p.x q ≤ b := by
    intro b h
    have hb' := hp.trans h
    obtain ⟨c,hc,hc'⟩ := exists_between ((one_div_lt hk hb').mp h)
    exact p.future_ordinary G hb' ((eventually_lower he hb hc').mono fun _ e => hc.trans_le e)
  have hn : ∀ᶠ q : ℕ in atTop, 0 ≤ ordinary G p.x q := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with q hq
    obtain ⟨h₁,h₂⟩ := error_bounds G p.hx (show 0 < q by omega)
    exact div_nonneg (neg_nonneg.mpr (log_nonpos h₁.le (by linarith)))
      (log_pos (by exact_mod_cast hq)).le
  have hi := isBoundedUnder_of_eventually_le (upper _ (lt_add_one _))
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ h =>
    limsup_le_of_le (isBoundedUnder_of_eventually_ge hn).isCoboundedUnder_le (upper _ h))
    (approach_pos hp fun _ h h' => le_limsup_of_frequently_le
      (p.often_ordinary G h (frequently_upper hb ((lt_one_div h hk).mp h'))) hi)

theorem uniformLimit (he : FiniteEstimate G p) (hb : Band G p.sigma L) :
    liminf (uniformRate G p.x) atTop = 1 / (kappa G p.sigma L + 1) := by
  have hk := kappa_pos hb
  have hk' : 0 < kappa G p.sigma L + 1 := by positivity
  have hp : 0 < 1 / (kappa G p.sigma L + 1) := by positivity
  have low : ∀ b : ℝ, 0 < b → b < 1 / (kappa G p.sigma L + 1) →
      ∀ᶠ Q : ℕ in atTop, b ≤ uniformRate G p.x Q :=
    fun _ h h' => p.future_uniform G h (eventually_upper hb ((lt_one_div h hk').mp h'))
  have high : ∀ b : ℝ, 1 / (kappa G p.sigma L + 1) < b →
      ∃ᶠ Q : ℕ in atTop, uniformRate G p.x Q ≤ b := by
    intro b h
    have hpos := hp.trans h
    obtain ⟨c,hc,hc'⟩ := exists_between ((one_div_lt hk' hpos).mp h)
    exact p.often_uniform G hpos hc (frequently_lower he hb hc')
  obtain ⟨a,ha,ha'⟩ := exists_between hp
  have hlo := isBoundedUnder_of_eventually_ge (low _ ha ha')
  have hhi : IsCoboundedUnder (· ≥ ·) atTop (uniformRate G p.x) := by
    refine ⟨1 / (kappa G p.sigma L + 1) + 1, fun b hb => ?_⟩
    obtain ⟨Q,hQ,hQ'⟩ := ((high _ (lt_add_one _)).and_eventually
      (show ∀ᶠ Q in atTop, b ≤ uniformRate G p.x Q from hb)).exists
    exact hQ'.trans hQ
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ h =>
    liminf_le_of_frequently_le (high _ h) hlo)
    (approach_pos hp fun _ h h' => le_liminf_of_le hhi (low _ h h'))

end Base

theorem integerExponents (G : Growth) {a : ℕ} (ha : 1 < a) :
    limsup (ordinary G a) atTop = G.c ∧ liminf (uniformRate G a) atTop = G.c / G.g := by
  have hb : Band G (integer a ha).sigma 0 := by rw [integer_sigma]; exact integer_band G
  have h := And.intro (Base.ordinaryLimit (integerEstimate G ha) hb)
    (Base.uniformLimit (integerEstimate G ha) hb)
  rw [integer_x, integer_sigma, integer_kappa, one_div_one_div, add_comm, ← G.inv_lo,
    one_div_one_div] at h
  exact h

end LacunaryReturn
