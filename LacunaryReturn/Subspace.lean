module

public import LacunaryReturn.Exponents
public import LacunaryReturn.Product

@[expose] public section
noncomputable section
namespace LacunaryReturn.Base
open Real Filter Finset

variable {G : Growth} {p : Base}

/-- (RT4) from the coordinate specialization of the finite-place subspace theorem. -/
theorem finiteEstimate (st : CoordinateSubspace p.a p.b) : FiniteEstimate G p := by
  intro r C ε hC hε
  by_contra h
  obtain ⟨M,hM,hbad⟩ := frequently_iff_seq_forall.mp (show ∃ᶠ M : ℕ in atTop, ¬
      (∀ (q : ℕ) (t : ℝ), let H := (M : ℝ) * log p.a
                          0 < q → p.a ^ M ∣ q → 0 < t → t ≤ G.c * H →
                          log q ≤ C * H → Live G p.x M q t r →
                          H + r * t ≤ log q + ε * H) from not_eventually.mp h)
  let H := fun n => (M n : ℝ) * log p.a
  have bad : ∀ n, ∃ (q : ℕ) (t : ℝ), 0 < q ∧ p.a ^ M n ∣ q ∧ 0 < t ∧ t ≤ G.c * H n ∧
      log q ≤ C * H n ∧ Live G p.x (M n) q t r ∧ log q + ε * H n < H n + r * t := by
    intro n
    have h := hbad n
    dsimp only at h
    push Not at h
    exact h
  choose q t hq hd hpos ht hsize live hfail using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let z := fun n => p.point G (M n) (q n)
  have hU : Tendsto M (U : Filter ℕ) atTop :=
    hM.mono_left (Ultrafilter.of_le _)
  obtain ⟨s,hs,h0,hf,i,m,c,hi,_,hc,he,hg⟩ := select_exchange G (U : Filter ℕ) z r
    (fun n k hk => p.point_nonzero (hq n) (live n) k hk)
  have ha : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hbnd : ∀ n, ∀ k ∈ s, (∃ w : ℤ, z n k * (p.b:ℚ) ^ (M n * G.g ^ r) = (w : ℚ)) ∧
      |(z n k : ℝ)| ≤ exp ((log 2 + C * log p.a) * M n) := by
    intro n k hk
    have hkr := Nat.le_of_lt_succ (mem_range.mp (hs hk))
    refine ⟨p.denominator G _ _ _ _ hkr, (p.point_size (live n) k hkr).trans ?_⟩
    have hp : 0 < t n := hpos n
    have hMn : 1 ≤ (M n : ℝ) := by
      have hn : M n ≠ 0 := by
        intro hmn
        have h := ht n
        simp [H, hmn] at h
        linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hqn := hq n
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity)]
    have hq' := hsize n
    unfold H at hq'
    linarith [mul_le_mul_of_nonneg_left hMn h₂.le]
  have had := st U M z s i c (G.g ^ r) (log 2 + C * log p.a) (ε * log p.a)
    h0 hi hc (by positivity) (by positivity) hU hf hbnd
  obtain ⟨n,hn,he'⟩ := (had.and he).exists
  have hu := hn.trans (p.product_bound (hq n) (hd n) (ht n) (live n) hs h0 hi he' hg)
  rw [exp_le_exp] at hu
  have hl := hfail n
  unfold H at hl
  linarith

/-- Both return-time limits and both exponents, for every reduced base,
conditional only on the stated coordinate subspace input. -/
theorem rationalPowers (st : CoordinateSubspace p.a p.b) {L : ℕ} (hb : Band G p.sigma L) :
    liminf (rate G p.x) atTop = kappa G p.sigma L ∧
    limsup (rate G p.x) atTop = kappa G p.sigma L + 1 ∧
    limsup (ordinary G p.x) atTop = 1 / kappa G p.sigma L ∧
    liminf (uniformRate G p.x) atTop = 1 / (kappa G p.sigma L + 1) := by
  have he := finiteEstimate (G := G) (p := p) st
  exact ⟨(returnLimits he hb).1, (returnLimits he hb).2, ordinaryLimit he hb, uniformLimit he hb⟩

end LacunaryReturn.Base
