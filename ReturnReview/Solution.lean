module

public import LacunaryReturn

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
  by
    let p : LacunaryReturn.Base := ⟨a,b,hb,hba,hab⟩
    intro x σ s E A R f
    have hA (t : ℝ) : A t = {q : ℕ | LacunaryReturn.Returns p.x t q} :=
      Set.ext fun _ => LacunaryReturn.returns_iff.symm
    have hR : R = LacunaryReturn.returnTime p.x := by
      ext t
      exact congrArg sInf (hA t)
    refine ⟨fun t _ => ?_, p.exists_band, fun L hl hu => ?_⟩
    · rw [hR, hA]
      exact ⟨p.returns t, fun _ h => LacunaryReturn.returnTime_le h⟩
    · have hf : f = LacunaryReturn.rate p.x := by unfold f; rw [hR]; rfl
      rw [hf]
      exact LacunaryReturn.exactExponents p (L := L) ⟨hl,hu⟩

end ReturnCertificate
