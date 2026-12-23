module

public import LacunaryReturn.Adelic
public import LacunaryReturn.Subspace

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Filter

/-- The full finite positive-prefix estimate, including nonintegral bases. -/
theorem Base.prefixBound (p : Base) : FiniteEstimate p :=
  Base.finiteEstimate p.coordinateSubspace

/-- Both return slopes and both approximation exponents for any
admissible choice of the band containing log(x) / log(a). -/
theorem exactExponents (p : Base) {L : ℕ} (hb : Band p.sigma L) :
    liminf (rate p.x) atTop = kappa p.sigma L ∧
    limsup (rate p.x) atTop = kappa p.sigma L + 1 ∧
    limsup (ordinary p.x) atTop = 1 / kappa p.sigma L ∧
    liminf (uniformRate p.x) atTop = 1 / (kappa p.sigma L + 1) :=
  Base.rationalPowers p.coordinateSubspace hb

/-- No band choice or approximation hypothesis is needed for the difference. -/
theorem gap_one (p : Base) :
    limsup (rate p.x) atTop - liminf (rate p.x) atTop = 1 :=
  Base.unitGap p.prefixBound

/-- Explicit input data, existence of a band and the formula for each valid band. -/
theorem rationalReturnTimes (a b : ℕ) (hb : 0 < b) (hba : b < a) (hab : a.Coprime b) :
    let x := (a : ℝ) / b
    let σ := Real.log x / Real.log a
    (∀ t : ℝ, 0 < returnTime x t ∧ error x (returnTime x t) ≤ Real.exp (-t)) ∧
    (∃ L, Band σ L) ∧
    ∀ L, Band σ L →
      liminf (rate x) atTop = kappa σ L ∧
      limsup (rate x) atTop = kappa σ L + 1 ∧
      limsup (ordinary x) atTop = 1 / kappa σ L ∧
      liminf (uniformRate x) atTop = 1 / (kappa σ L + 1) := by
  let p : Base := ⟨a,b,hb,hba,hab⟩
  exact ⟨fun t => returns_iff.mp (p.returns t), p.exists_band, fun _ h => exactExponents p h⟩

end LacunaryReturn
