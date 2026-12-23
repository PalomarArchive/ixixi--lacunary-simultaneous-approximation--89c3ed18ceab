module

public import LacunaryReturn.Upper
public import LacunaryReturn.Lower

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real

/-- The two affine costs are compared on a closed phase interval. -/
theorem cost_bounds {σ H u : ℝ} {L : ℕ} (hb : Band σ L) (hH : 0 < H)
    (hlo : 2 * H ≤ 3 * u) (hhi : u ≤ 2 * H) :
    (u ≤ switch σ L * H → kappa σ L * u ≤ H + L * u ∧
      H + L * u ≤ (kappa σ L + 1) * u) ∧
    (switch σ L * H ≤ u → kappa σ L * u ≤ H + (L + 1 : ℝ) * u ∧
      H + (L + 1 : ℝ) * u ≤ (kappa σ L + 1) * u) := by
  obtain ⟨hw, hw'⟩ := band_iff.mp hb
  have hp : 0 < switch σ L := by linarith
  have hu : 0 < u := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hw hu.le
  have h₂ := mul_le_mul_of_nonneg_right hw' hu.le
  have h₃ := mul_le_mul_of_nonneg_left hlo hp.le
  have h₄ := mul_le_mul_of_nonneg_left hhi hp.le
  unfold kappa
  constructor <;> intro h <;> constructor <;> field_simp <;> linarith

namespace Base
variable {p : Base} {L j : ℕ} {u : ℝ}

theorem level_before (hb : Band p.sigma L) (hlo : 2 * scale p.a j ≤ 3 * u)
    {k : ℕ} (hk : k < L) :
    3 ^ (j + (k+1)) * log p.x ≤ scale p.a j + (k + 1 : ℝ) * u := by
  have h := hb.2.trans (cut_anti.antitone (show k+1 ≤ L from hk))
  unfold cut at h
  rw [le_div_iff₀ (by positivity), pow_succ _ (k+1)] at h
  push_cast at h
  rw [p.tail_level]
  linarith only [mul_le_mul_of_nonneg_right h (scale_pos p.ha j).le,
    mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℝ) ≤ k + 1)]

theorem level_after (hb : Band p.sigma L) (hhi : u ≤ 2 * scale p.a j) :
    scale p.a j + (↑(L+1 : ℕ) + 1 : ℝ) * u ≤ 3 ^ (j + ((L+1)+1)) * log p.x := by
  have h := hb.1
  unfold cut at h
  rw [div_le_iff₀ (by positivity)] at h
  rw [p.tail_level]
  push_cast at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h (scale_pos p.ha j).le,
    mul_le_mul_of_nonneg_left hhi (by positivity : (0:ℝ) ≤ (L : ℝ) + 1 + 1)]

theorem level_at (p : Base) (j L : ℕ) :
    3 ^ (j + (L+1)) * log p.x =
      scale p.a j + (L + 1 : ℝ) * (switch p.sigma L * scale p.a j) := by
  rw [p.tail_level, switch_eq]
  ring

theorem upper_profile (hb : Band p.sigma L) (hu : 1 ≤ u)
    (hlo : 2 * scale p.a j ≤ 3 * u) (hhi : u ≤ 2 * scale p.a j) :
    ∃ q, Returns p.x (u - 1) q ∧ log q ≤ (kappa p.sigma L + 1) * u ∧
      (u = switch p.sigma L * scale p.a j → log q ≤ kappa p.sigma L * u) := by
  have hc := cost_bounds hb (scale_pos p.ha j) hlo hhi
  rcases le_or_gt u (switch p.sigma L * scale p.a j) with h | h
  · have htail : scale p.a j + (L + 1 : ℝ) * u ≤ 3 ^ (j + (L+1)) * log p.x := by
      rw [level_at]
      gcongr
    obtain ⟨q,hq,hq'⟩ := p.upper hu htail
    refine ⟨q, hq, hq'.trans (hc.1 h).2, fun he => ?_⟩
    linarith [ (hc.2 he.ge).2 ]
  · obtain ⟨q,hq,hq'⟩ := p.upper hu (level_after hb hhi)
    push_cast at hq'
    exact ⟨q, hq, hq'.trans (hc.2 h.le).2, fun he => (h.ne he.symm).elim⟩

theorem returns (p : Base) (t : ℝ) : Returns p.x t (returnTime p.x t) := by
  obtain ⟨L, hb⟩ := p.exists_band
  let u := max (log p.a) (max 1 (t+1))
  obtain ⟨j, hlo, hhi⟩ := p.phase (show log p.a ≤ u from le_max_left _ _)
  have hu : max 1 (t+1) ≤ u := le_max_right _ _
  obtain ⟨q,hq,_⟩ := upper_profile hb ((le_max_left _ _).trans hu) hlo hhi
  exact returns_min (q := q) ⟨hq.1, fun i => (hq.2 i).trans
    (exp_le_exp.mpr (by linarith [(le_max_right _ _).trans hu]))⟩

theorem lower_profile (he : FiniteEstimate p) (hb : Band p.sigma L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ j : ℕ, ∀ u : ℝ, B ≤ u →
      2 * scale p.a j ≤ 3 * u → u ≤ 2 * scale p.a j →
      ∀ q, Returns p.x ((1+δ)*u) q →
        kappa p.sigma L * u ≤ log q + δ / 2 * u ∧
        (u = switch p.sigma L * scale p.a j →
          (kappa p.sigma L + 1) * u ≤ log q + δ / 2 * u) := by
  obtain ⟨b, est⟩ := prefix_estimates he L hδ
  refine ⟨max (2*b) (log p.a), fun j u hu hlo hhi q hq => ?_⟩
  rw [max_le_iff] at hu
  have hu' : 0 < u := by linarith [scale_pos p.ha j]
  have ht : log p.a < (1 + δ) * u := by linarith [mul_pos hδ hu']
  have hc := cost_bounds hb (scale_pos p.ha j) hlo hhi
  have hs := est j (by linarith)
  rcases lt_or_ge u (switch p.sigma L * scale p.a j) with h | h
  · have hL := lower (r := L) hδ hu' ht hlo (fun _ hk => level_before hb hlo hk)
      (fun k hk n hn hd => hs k (by omega) n u hn hd hlo hhi) hq
    exact ⟨(hc.1 h.le).1.trans hL, fun he => (h.ne he).elim⟩
  · have hprev : ∀ k < L+1, 3 ^ (j + (k+1)) * log p.x ≤ scale p.a j + (k + 1 : ℝ) * u := by
      intro k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact level_before hb hlo hk
      · rw [level_at]; gcongr
    have hL := lower hδ hu' ht hlo hprev (fun k hk n hn hd => hs k hk n u hn hd hlo hhi) hq
    push_cast at hL
    refine ⟨(hc.2 h).1.trans hL, fun he => ?_⟩
    linarith [(hc.1 he.le).1]

end Base
end LacunaryReturn
