module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup

/-! Comparator statement only. No proof module imports this challenge. -/
public section

open Real Filter

namespace ReturnCertificate

/-- The four approximation exponents for a reduced rational greater than one.
The nearest integer at a tie can be either minimizer. -/
theorem rational_powers (a b : ℕ) (hb : 0 < b) (hba : b < a) (hab : a.Coprime b) :
    let x := (a : ℝ) / b
    let σ := log x / log a
    let s := fun j : ℕ => (2*j + 3 : ℝ) / 3^(j+1)
    let E := fun q : ℕ => ⨆ i : ℕ,
      |(q:ℝ) / x^(3^i : ℕ) - (round ((q:ℝ) / x^(3^i : ℕ)) : ℝ)|
    let A := fun t : ℝ => {q : ℕ | 0 < q ∧ E q ≤ exp (-t)}
    let R := fun t : ℝ => sInf (A t)
    let f := fun t : ℝ => log (R t) / t
    (∀ t : ℝ, 0 < t → IsLeast (A t) (R t)) ∧
    (∃ L : ℕ, s (L+1) ≤ σ ∧ σ ≤ s L) ∧
    ∀ L : ℕ, s (L+1) ≤ σ → σ ≤ s L →
      let v := (3^(L+1) * σ - 1) / (L + 1 : ℝ)
      let κ := (L:ℝ) + 1 / v
      liminf f atTop = κ ∧ limsup f atTop = κ + 1 ∧
      limsup (fun q : ℕ => -log (E q) / log q) atTop = 1 / κ ∧
      liminf (fun Q : ℕ => -log (sInf (E '' Set.Icc 1 Q)) / log Q) atTop = 1 / (κ + 1) :=
  by sorry

end ReturnCertificate
