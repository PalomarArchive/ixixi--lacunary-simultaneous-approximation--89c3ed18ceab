module

public import LacunaryReturn.Upper
public import LacunaryReturn.Lower

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real

/-- The two affine costs are compared on a closed phase interval. -/
theorem cost_bounds {G : Growth} {σ H u : ℝ} {L : ℕ} (hb : Band G σ L) (hH : 0 < H)
    (hlo : G.c * H ≤ (G.g:ℝ) * u) (hhi : u ≤ G.c * H) :
    (u ≤ switch G σ L * H → kappa G σ L * u ≤ H + L * u ∧
      H + L * u ≤ (kappa G σ L + 1) * u) ∧
    (switch G σ L * H ≤ u → kappa G σ L * u ≤ H + (L + 1 : ℝ) * u ∧
      H + (L + 1 : ℝ) * u ≤ (kappa G σ L + 1) * u) := by
  obtain ⟨hw, hw'⟩ := band_iff.mp hb
  have hp := hb.switch_pos
  have hu := G.left_pos hH hlo
  have hl : H ≤ (1 + 1/G.c)*u := by
    rw [← G.inv_lo, one_div, le_inv_mul_iff₀ G.lo_pos]
    exact G.lo_iff.mpr hlo
  have hr : (1/G.c)*u ≤ H := by
    rw [one_div, inv_mul_le_iff₀ G.c_pos]
    exact hhi
  have h₁ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le G.lo_pos hw) hu.le
  have h₂ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp hw') hu.le
  rw [G.inv_lo] at h₁
  unfold kappa
  constructor
  · intro h
    have ht : (1/switch G σ L)*u ≤ H := by
      rw [one_div, inv_mul_le_iff₀ hp]
      exact h
    constructor <;> linarith
  · intro h
    have ht : H ≤ (1/switch G σ L)*u := by
      rw [one_div, le_inv_mul_iff₀ hp]
      exact h
    constructor <;> linarith

namespace Base
variable {G : Growth} {p : Base} {L j : ℕ} {u : ℝ}

theorem level_before (hb : Band G p.sigma L) (hlo : G.c * scale G p.a j ≤ (G.g:ℝ) * u)
    {k : ℕ} (hk : k < L) :
    (G.g:ℝ) ^ (j + (k+1)) * log p.x ≤ scale G p.a j + (k + 1 : ℝ) * u := by
  have h := (switch_mono G k).monotone
    (hb.2.trans ((cut_anti G).antitone (show k+1 ≤ L from hk)))
  change switch G p.sigma k ≤ switch G (cut G (k+1)) k at h
  rw [switch_lower] at h
  rw [p.tail_level, switch_eq, add_mul 1 _ (scale G p.a j), one_mul, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h (scale_pos G p.ha j).le).trans (G.lo_iff.mpr hlo))
      (by positivity)) _

theorem level_after (hb : Band G p.sigma L) (hhi : u ≤ G.c * scale G p.a j) :
    scale G p.a j + (↑(L+1 : ℕ) + 1 : ℝ) * u ≤ (G.g:ℝ) ^ (j + ((L+1)+1)) * log p.x := by
  have h := (switch_mono G (L+1)).monotone hb.1
  change switch G (cut G (L+1)) (L+1) ≤ switch G p.sigma (L+1) at h
  rw [switch_upper] at h
  rw [p.tail_level, switch_eq, add_mul 1 _ (scale G p.a j), one_mul, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hhi.trans (mul_le_mul_of_nonneg_right h (scale_pos G p.ha j).le))
      (by positivity)) _

theorem level_at (p : Base) (j L : ℕ) :
    (G.g:ℝ) ^ (j + (L+1)) * log p.x =
      scale G p.a j + (L + 1 : ℝ) * (switch G p.sigma L * scale G p.a j) := by
  rw [p.tail_level, switch_eq]
  ring

theorem upper_profile (hb : Band G p.sigma L) (hu : 0 ≤ u)
    (hlo : G.c * scale G p.a j ≤ (G.g:ℝ) * u) (hhi : u ≤ G.c * scale G p.a j) :
    ∃ q, Returns G p.x u q ∧ log q ≤ (kappa G p.sigma L + 1) * u ∧
      (u = switch G p.sigma L * scale G p.a j → log q ≤ kappa G p.sigma L * u) := by
  have hc := cost_bounds hb (scale_pos G p.ha j) hlo hhi
  rcases le_or_gt u (switch G p.sigma L * scale G p.a j) with h | h
  · have htail : scale G p.a j + (L + 1 : ℝ) * u ≤ (G.g:ℝ) ^ (j + (L+1)) * log p.x := by
      rw [level_at]
      gcongr
    obtain ⟨q,hq,hq'⟩ := p.upper_exact G hu htail
    refine ⟨q, hq, hq'.trans (hc.1 h).2, fun he => ?_⟩
    linarith [ (hc.2 he.ge).2 ]
  · obtain ⟨q,hq,hq'⟩ := p.upper_exact G hu (level_after hb hhi)
    push_cast at hq'
    exact ⟨q, hq, hq'.trans (hc.2 h.le).2, fun he => (h.ne he.symm).elim⟩

theorem returns (G : Growth) (p : Base) (t : ℝ) : Returns G p.x t (returnTime G p.x t) := by
  obtain ⟨L, hb⟩ := p.exists_band G
  let u := max (log p.a) (max 0 t)
  obtain ⟨j, hlo, hhi⟩ := p.phase G (show log p.a ≤ u from le_max_left _ _)
  have hu : max 0 t ≤ u := le_max_right _ _
  obtain ⟨q,hq,_⟩ := upper_profile hb ((le_max_left _ _).trans hu) hlo hhi
  exact returns_min (q := q) ⟨hq.1, fun i => (hq.2 i).trans
    (exp_le_exp.mpr (by linarith [(le_max_right _ _).trans hu]))⟩

theorem lower_profile (he : FiniteEstimate G p) (hb : Band G p.sigma L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ j : ℕ, ∀ u : ℝ, B ≤ u →
      G.c * scale G p.a j ≤ (G.g:ℝ) * u → u ≤ G.c * scale G p.a j →
      ∀ q, Returns G p.x ((1+δ)*u) q →
        kappa G p.sigma L * u ≤ log q + δ / 2 * u ∧
        (u = switch G p.sigma L * scale G p.a j →
          (kappa G p.sigma L + 1) * u ≤ log q + δ / 2 * u) := by
  obtain ⟨b, est⟩ := prefix_estimates he L hδ
  refine ⟨max (G.c*b) (log p.a), fun j u hu hlo hhi q hq => ?_⟩
  rw [max_le_iff] at hu
  have hu' : 0 < u := G.left_pos (scale_pos G p.ha j) hlo
  have ht : log p.a < (1 + δ) * u := by linarith [mul_pos hδ hu']
  have hc := cost_bounds hb (scale_pos G p.ha j) hlo hhi
  have hs := est j (le_of_mul_le_mul_left (hu.1.trans hhi) G.c_pos)
  rcases lt_or_ge u (switch G p.sigma L * scale G p.a j) with h | h
  · have hL := lower (r := L) hδ hu' ht hlo (fun _ hk => level_before hb hlo hk)
      (fun k hk n hn hd => hs k (by omega) n u hn hd hlo hhi) hq
    exact ⟨(hc.1 h.le).1.trans hL, fun he => (h.ne he).elim⟩
  · have hprev : ∀ k < L+1, (G.g:ℝ) ^ (j + (k+1)) * log p.x ≤ scale G p.a j + (k + 1 : ℝ) * u := by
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
