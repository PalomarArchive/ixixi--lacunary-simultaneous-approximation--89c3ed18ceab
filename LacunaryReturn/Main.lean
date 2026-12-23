module

public import LacunaryReturn.Adelic
public import LacunaryReturn.Subspace

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Filter Real

/-- The full finite positive-prefix estimate, including nonintegral bases. -/
theorem Base.prefixBound (G : Growth) (p : Base) : FiniteEstimate G p :=
  Base.finiteEstimate p.coordinateSubspace

/-- Both return slopes and both approximation exponents for any
admissible choice of the band containing log(x) / log(a). -/
theorem exactExponents {G : Growth} (p : Base) {L : ℕ} (hb : Band G p.sigma L) :
    liminf (rate G p.x) atTop = kappa G p.sigma L ∧
    limsup (rate G p.x) atTop = kappa G p.sigma L + 1 ∧
    limsup (ordinary G p.x) atTop = 1 / kappa G p.sigma L ∧
    liminf (uniformRate G p.x) atTop = 1 / (kappa G p.sigma L + 1) :=
  Base.rationalPowers p.coordinateSubspace hb

/-- No band choice or approximation hypothesis is needed for the difference. -/
theorem gap_one (G : Growth) (p : Base) :
    limsup (rate G p.x) atTop - liminf (rate G p.x) atTop = 1 :=
  Base.unitGap (p.prefixBound G)

/-- Explicit input data, existence of a band and the formula for each valid band. -/
theorem rationalReturnTimes (G : Growth) (a b : ℕ) (hb : 0 < b) (hba : b < a) (hab : a.Coprime b) :
    let x := (a : ℝ) / b
    let σ := Real.log x / Real.log a
    (∀ t : ℝ, 0 < returnTime G x t ∧ error G x (returnTime G x t) ≤ Real.exp (-t)) ∧
    (∃ L, Band G σ L) ∧
    ∀ L, Band G σ L →
      liminf (rate G x) atTop = kappa G σ L ∧
      limsup (rate G x) atTop = kappa G σ L + 1 ∧
      limsup (ordinary G x) atTop = 1 / kappa G σ L ∧
      liminf (uniformRate G x) atTop = 1 / (kappa G σ L + 1) := by
  let p : Base := ⟨a,b,hb,hba,hab⟩
  exact ⟨fun t => returns_iff.mp (p.returns G t), p.exists_band G, fun _ h => exactExponents p h⟩

/-- The identity relating the two exponents in Corollary 1.2. -/
theorem exponentRelation (G : Growth) (p : Base) :
    let ω := limsup (ordinary G p.x) atTop
    liminf (uniformRate G p.x) atTop = ω / (1 + ω) := by
  obtain ⟨L,hb⟩ := p.exists_band G
  have hk := kappa_pos hb
  obtain ⟨_,_,ho,hu⟩ := exactExponents p hb
  dsimp only
  rw [ho, hu]
  field_simp

namespace Base
variable (G : Growth) (p : Base)

/-- Lemma 3.1 with an arbitrary positive nearest integer at each tie. -/
theorem prefixNearest (r : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (q : ℕ) (t : ℝ),
      let H := (M:ℝ) * log p.a
      0 < q → p.a ^ M ∣ q → 0 < t → t ≤ G.c * H → log q ≤ C * H →
      (∀ i : ℕ, 1 ≤ i → i ≤ r →
        let y := (q:ℝ) / (p.x ^ M) ^ (G.g ^ i)
        ∃ h : ℤ, 0 < h ∧ |y - h| = nearest y ∧ |y - h| ≤ exp (-t)) →
      H + r * t ≤ log q + ε * H := by
  filter_upwards [p.prefixBound G r C ε hC hε] with M hM
  intro q t H hq hd ht ht' hs hn
  apply hM q t hq hd ht ht' hs
  intro k hk
  obtain ⟨m, hm, he, hb⟩ := hn (k+1) (by omega) hk
  rw [pow_mul]
  refine ⟨?_, he.symm.trans_le hb⟩
  rw [round_eq, Int.lt_floor_iff, Int.cast_zero]
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m from hm)
  linarith [(abs_le.mp (he.trans_le (nearest_bounds _).2)).1]

/-- Lemma 4.1 at its stated precision, also when the tail inequality is tight. -/
theorem upperBound {j r : ℕ} {u : ℝ} (hu : 0 < u)
    (h : scale G p.a j + (r + 1 : ℝ) * u ≤
      (G.g:ℝ)^(r+1) * p.sigma * scale G p.a j) :
    ∃ q : ℕ, 0 < q ∧ error G p.x q ≤ exp (-u) ∧ log q ≤ scale G p.a j + r * u := by
  rw [← p.tail_level] at h
  obtain ⟨q,hr,hh⟩ := p.upper_exact G hu.le h
  exact ⟨q,hr.1,(returns_iff.mp hr).2,hh⟩

/-- Lemma 4.2 with one threshold for all scales and prefix lengths. -/
theorem lowerBound (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ∀ j : ℕ, G.lo * scale G p.a j ≤ u → u ≤ G.c * scale G p.a j →
      ∀ r ≤ L+1, (∀ k < r, (G.g:ℝ)^(k+1) * p.sigma * scale G p.a j ≤
        scale G p.a j + (k + 1 : ℝ) * u) →
      ∀ q : ℕ, 0 < q → error G p.x q ≤ exp (-((1+δ)*u)) →
        scale G p.a j + r * u ≤ log q + δ / 2 * u := by
  obtain ⟨B,hB⟩ := prefix_estimates (p.prefixBound G) L hδ
  filter_upwards [eventually_ge_atTop (G.c * B), eventually_ge_atTop (log p.a)] with u hu ht
  intro j hl hh r hr hprev q hq he
  have hlo := G.lo_iff.mp hl
  have hu' := G.left_pos (scale_pos G p.ha j) hlo
  have est := hB j (le_of_mul_le_mul_left (hu.trans hh) G.c_pos)
  exact lower hδ hu' (by linarith [mul_pos hδ hu']) hlo
    (fun k hk => by rw [p.tail_level]; exact hprev k hk)
    (fun k hk n hn hd => est k (hk.trans hr) n u hn hd hlo hh)
    (returns_iff.mpr ⟨hq,he⟩)

end Base
end LacunaryReturn
