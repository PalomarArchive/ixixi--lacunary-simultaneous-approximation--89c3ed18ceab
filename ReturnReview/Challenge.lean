module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup

/-! Comparator statement only. No proof module imports this challenge. -/
public section

open Real Filter Topology

namespace ReturnCertificate

/-- Fixed phases, cluster set and both exponents for every integer ratio. -/
theorem geometric_powers (g a b : ℕ) (hg : 2 ≤ g) (hb : 0 < b) (hba : b < a) (hab : a.Coprime b) :
    let x := (a : ℝ) / b
    let σ := log x / log a
    let c := (g : ℝ) - 1
    let s := fun j : ℕ => (c*j + g) / (g:ℝ)^(j+1)
    let E := fun q : ℕ => ⨆ i : ℕ,
      |(q:ℝ) / x^(g^i : ℕ) - (round ((q:ℝ) / x^(g^i : ℕ)) : ℝ)|
    let A := fun t : ℝ => {q : ℕ | 0 < q ∧ E q ≤ exp (-t)}
    let R := fun t : ℝ => sInf (A t)
    let f := fun t : ℝ => log (R t) / t
    (∀ t : ℝ, 0 < t → IsLeast (A t) (R t)) ∧
    (∃ L : ℕ, s (L+1) ≤ σ ∧ σ ≤ s L) ∧
    ∀ L : ℕ, s (L+1) ≤ σ → σ ≤ s L →
      let v := ((g:ℝ)^(L+1) * σ - 1) / (L + 1 : ℝ)
      let κ := (L:ℝ) + 1 / v
      liminf f atTop = κ ∧ limsup f atTop = κ + 1 ∧
      limsup (fun q : ℕ => -log (E q) / log q) atTop = 1 / κ ∧
      liminf (fun Q : ℕ => -log (sInf (E '' Set.Icc 1 Q)) / log Q) atTop = 1 / (κ + 1) ∧
      (∀ y : ℝ, MapClusterPt y atTop f ↔ y ∈ Set.Icc κ (κ + 1)) ∧
      ∀ u : ℝ, c / g < u → u ≤ c →
        let t := fun j : ℕ => f (u * ((g:ℝ)^j * log a))
        (u ≤ v → Tendsto t atTop (𝓝 ((L : ℝ) + 1 / u))) ∧
        (v < u → Tendsto t atTop (𝓝 ((L : ℝ) + 1 + 1 / u))) :=
  by sorry

end ReturnCertificate
