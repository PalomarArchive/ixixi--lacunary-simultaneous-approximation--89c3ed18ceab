module

public import LacunaryReturn

public section

open Real Filter Topology

namespace ReturnCertificate

open LacunaryReturn

private theorem certificate (G : Growth) (p : Base) :
    let σ := p.sigma
    let c := G.c
    let s := cut G
    let E := fun q : ℕ => error G p.x q
    let A := fun t : ℝ => {q : ℕ | 0 < q ∧ E q ≤ exp (-t)}
    let R := fun t : ℝ => sInf (A t)
    let f := fun t : ℝ => log (R t) / t
    (∀ t : ℝ, 0 < t → IsLeast (A t) (R t)) ∧
    (∃ L : ℕ, s (L+1) ≤ σ ∧ σ ≤ s L) ∧
    ∀ L : ℕ, s (L+1) ≤ σ → σ ≤ s L →
      let v := switch G σ L
      let κ := kappa G σ L
      liminf f atTop = κ ∧ limsup f atTop = κ + 1 ∧
      limsup (fun q : ℕ => -log (E q) / log q) atTop = 1 / κ ∧
      liminf (fun Q : ℕ => -log (sInf (E '' Set.Icc 1 Q)) / log Q) atTop = 1 / (κ + 1) ∧
      (∀ y : ℝ, MapClusterPt y atTop f ↔ y ∈ Set.Icc κ (κ + 1)) ∧
      ∀ u : ℝ, G.lo < u → u ≤ c →
        let t := fun j : ℕ => f (u * scale G p.a j)
        (u ≤ v → Tendsto t atTop (𝓝 ((L : ℝ) + 1 / u))) ∧
        (v < u → Tendsto t atTop (𝓝 ((L : ℝ) + 1 + 1 / u))) := by
  intro σ c s E A R f
  have hA (t : ℝ) : A t = {q : ℕ | Returns G p.x t q} :=
    Set.ext fun _ => returns_iff.symm
  have hR : R = returnTime G p.x := by
    ext t
    exact congrArg sInf (hA t)
  refine ⟨fun t _ => ?_, p.exists_band G, fun L hl hu => ?_⟩
  · rw [hR, hA]
    exact ⟨p.returns G t, fun _ h => returnTime_le h⟩
  · have hf : f = rate G p.x := by unfold f; rw [hR]; rfl
    rw [hf]
    have hb' : Band G p.sigma L := ⟨hl,hu⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := exactExponents p hb'
    refine ⟨h₁,h₂,h₃,h₄,clusterInterval p hb',fun u lo hi => ?_⟩
    have h := fixedPhase p hb' lo hi
    exact ⟨fun hl => by rwa [ite_eq_left hl] at h,
      fun hr => by rwa [ite_eq_right hr.not_ge] at h⟩

/-- The complete theorem, with the ratio and the rational base explicit.
The nearest integer at a tie can be either minimizer. -/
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
        (v < u → Tendsto t atTop (𝓝 ((L : ℝ) + 1 + 1 / u))) := by
  simpa only [Base.sigma, Base.x, Growth.c, Growth.lo, cut, switch, kappa, error, coord, nearest, scale]
    using certificate ⟨g,hg⟩ ⟨a,b,hb,hba,hab⟩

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
    have h := geometric_powers 3 a b (by decide) hb hba hab
    norm_num only [Nat.cast_ofNat, show (3:ℝ) - 1 = 2 by norm_num] at h
    refine ⟨h.1,h.2.1,fun L hl hu => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.2.2 L hl hu
    exact ⟨h₁,h₂,h₃,h₄⟩

end ReturnCertificate
