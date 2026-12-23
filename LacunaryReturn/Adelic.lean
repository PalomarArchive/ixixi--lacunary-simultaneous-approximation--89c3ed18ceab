module

public import LacunaryReturn.Clearing
public import DiophantineApproximation.LinearFormSubspaces
public import DiophantineApproximation.SubspaceAffine
public import DiophantineApproximation.RationalPlaces

@[expose] public section
noncomputable section
namespace LacunaryReturn
open NumberField IsDedekindDomain Real Finset Module Filter Height
open scoped Classical

private abbrev PrimeIdeal := HeightOneSpectrum (𝓞 ℚ)

private def ideal (p : Nat.Primes) : PrimeIdeal := (Rat.finitePlace p).maximalIdeal

private theorem ideal_inj : Function.Injective ideal :=
  FinitePlace.maximalIdeal_injective.comp Rat.finitePlace_injective

private def supportAt (a : ℕ) : Finset PrimeIdeal :=
  (a.primeFactors.subtype Nat.Prime).image ideal

private theorem disjoint_support {a b : ℕ} (hab : a.Coprime b) :
    Disjoint (supportAt a) (supportAt b) := by
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  obtain ⟨q,hq,h⟩ := mem_image.mp hv'
  obtain rfl := ideal_inj h
  exact disjoint_left.mp hab.disjoint_primeFactors (mem_subtype.mp hp) (mem_subtype.mp hq)

private theorem support_product (a : ℕ) (x : ℚ) :
    (∏ v ∈ supportAt a, (FinitePlace.mk v).1 x) = places a x := by
  unfold supportAt
  erw [prod_image ideal_inj.injOn]
  simp only [ideal, FinitePlace.mk_maximalIdeal, ← FinitePlace.coe_apply, Rat.finitePlace_apply]
  exact prod_subtype_of_mem (fun p => (padicNorm p x : ℝ))
    (fun p hp => Nat.prime_of_mem_primeFactors hp)

private def differences {ι : Type} [DecidableEq ι] (o : ι) (j : ι) : Dual ℚ (ι → ℚ) :=
  if j = o then LinearMap.proj o else (LinearMap.proj j : Dual ℚ (ι → ℚ)) - (LinearMap.proj o : Dual ℚ (ι → ℚ))

private theorem li_diff {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι) :
    LinearIndependent ℚ (differences o) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  let v : ι → ℚ := fun i => (if i = o then 0 else if i = k then 1 else 0) +
    (if k = o then 1 else 0)
  have h (j : ι) : differences o j v = if j = k then 1 else 0 := by
    by_cases e : j = o
    · subst j; simp [differences, v, eq_comm]
    · simp [differences, e, v]
  have hx := LinearMap.congr_fun hg v
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, h] using hx

private def systems {ι : Type} [Fintype ι] [DecidableEq ι] (o i : ι) (c : ι → ℚ)
    (a : ℕ) (v : AbsoluteValue ℚ ℝ) : ι → Dual ℚ (ι → ℚ) :=
  if v = Rat.infinitePlace.1 then differences o
  else if ∃ p ∈ supportAt a, (FinitePlace.mk p).1 = v then Dual.projWithSum c i
  else fun j => LinearMap.proj j

private theorem systems_fin {ι : Type} [Fintype ι] [DecidableEq ι] (o i : ι) (c : ι → ℚ)
    (a : ℕ) (v : PrimeIdeal) :
    systems o i c a (FinitePlace.mk v).1 =
      if v ∈ supportAt a then Dual.projWithSum c i else fun j => LinearMap.proj j := by
  have hne : (FinitePlace.mk v).1 ≠ Rat.infinitePlace.1 := by
    intro h
    have he := (FinitePlace.mk v).apply_intCast_le_one 2
    rw [FinitePlace.coe_apply, h, ← InfinitePlace.coe_apply, Rat.infinitePlace_apply] at he
    norm_num at he
  rw [systems, ite_eq_right hne]
  have e : (∃ p ∈ supportAt a, (FinitePlace.mk p).1 = (FinitePlace.mk v).1) ↔ v ∈ supportAt a := by
    refine ⟨?_,fun h => ⟨v,h,rfl⟩⟩
    rintro ⟨w,hw,h⟩
    have he := congrArg FinitePlace.maximalIdeal (Subtype.ext h : FinitePlace.mk w = FinitePlace.mk v)
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at he
    exact he ▸ hw
  simp only [e]

private theorem li_systems {ι : Type} [Fintype ι] [DecidableEq ι] (o i : ι) (c : ι → ℚ)
    (hc : c i ≠ 0) (a : ℕ) (v : AbsoluteValue ℚ ℝ) :
    LinearIndependent ℚ (systems o i c a v) := by
  rw [systems]
  split
  · exact li_diff o
  split
  · exact Dual.linearIndependent_projWithSum hc
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hx := LinearMap.congr_fun hg (Pi.single j 1)
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, Pi.single_apply] using hx

private theorem at_infinity {s : Finset ℕ} (h0 : 0 ∈ s) (z : ℕ → ℚ) :
    (∏ j : s, Rat.infinitePlace.1
      (differences (⟨0,h0⟩ : s) j (fun k => z k))) =
      |(z 0 : ℝ)| * ∏ k ∈ s.erase 0, |(z k : ℝ) - (z 0 : ℝ)| := by
  let f (j : ℕ) := if j = 0 then |(z 0:ℝ)| else |(z j : ℝ) - (z 0:ℝ)|
  calc
    _ = ∏ j : s, f j := by
      apply prod_congr rfl
      intro j _
      rw [← InfinitePlace.coe_apply, Rat.infinitePlace_apply, Rat.cast_abs]
      by_cases h : j = (⟨0,h0⟩ : s)
      · subst j; simp [differences, f]
      · have h' : j.val ≠ 0 := fun he => h (Subtype.ext he)
        simp [differences, f, h, h']
    _ = _ := by
      rw [prod_coe_sort, ← mul_prod_erase _ f h0, show f 0 = |(z 0:ℝ)| by simp [f]]
      exact congrArg _ (prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1)

private theorem affine_eq {a b : ℕ} (hab : a.Coprime b) {s : Finset ℕ} (h0 : 0 ∈ s)
    {i : ℕ} (hi : i ∈ s) (c z : ℕ → ℚ) :
    affineProd (supportAt a ∪ supportAt b) (fun v : AbsoluteValue ℚ ℝ => v)
      (systems (⟨0,h0⟩ : s) ⟨i,hi⟩ (fun j => c j) a) (fun j => z j) =
      localProduct a b s i c z := by
  let L := systems (⟨0,h0⟩ : s) ⟨i,hi⟩ (fun j => c j) a
  let y (j : s) := z j
  let u (k : ℕ) := if k = i then form s c z else z k
  have hA : (∏ v ∈ supportAt a, ∏ k : s, (FinitePlace.mk v).1
      (L (FinitePlace.mk v).1 k y)) = ∏ k ∈ s, places a (u k) := by
    rw [Finset.prod_comm]
    conv_rhs => rw [← prod_coe_sort]
    apply prod_congr rfl
    intro k _
    rw [← support_product]
    apply prod_congr rfl
    intro v hv
    unfold L
    rw [systems_fin, ite_eq_left hv]
    by_cases e : k.val = i
    · have ek : k = (⟨i,hi⟩ : s) := Subtype.ext e
      rw [ek, Dual.projWithSum_self, Dual.sumForm_apply]
      simp only [u, ite_eq_left rfl, y, form]
      exact congrArg _ (sum_coe_sort s (fun k => c k * z k))
    · have hk : k ≠ (⟨i,hi⟩ : s) := fun he => e (congrArg Subtype.val he)
      rw [Dual.projWithSum_of_ne hk]
      simp [u,e,y]
  have hB : (∏ v ∈ supportAt b, ∏ k : s, (FinitePlace.mk v).1
      (L (FinitePlace.mk v).1 k y)) = ∏ k ∈ s, places b (z k) := by
    rw [Finset.prod_comm]
    conv_rhs => rw [← prod_coe_sort]
    apply prod_congr rfl
    intro k _
    rw [← support_product]
    apply prod_congr rfl
    intro v hv
    unfold L
    rw [systems_fin, ite_eq_right (disjoint_left.mp (disjoint_support hab).symm hv)]
    rfl
  have hinf : (∏ v : InfinitePlace ℚ, (∏ k : s, v.1 (L v.1 k y)) ^ v.mult) =
      |(z 0 : ℝ)| * ∏ k ∈ s.erase 0, |(z k : ℝ) - (z 0 : ℝ)| := by
    rw [Fintype.prod_unique, Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace,
      InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one]
    simp only [L, systems, ite_true]
    exact at_infinity h0 z
  have halg : ∀ q : ℚ, algebraMap ℚ ℚ q = q := fun _ => rfl
  unfold affineProd
  simp only [halg]
  rw [prod_union (disjoint_support hab), hinf, hA, hB,
    ← mul_prod_erase _ (fun k => places b (z k)) h0, localProduct, prod_mul_distrib]
  unfold u
  ring


private theorem avoid_space {U : Ultrafilter ℕ} {s : Finset ℕ} {z : ℕ → ℕ → ℚ}
    (hf : FreeOn U z s) {W : Submodule ℚ (s → ℚ)} (hW : W ≠ ⊤) :
    ¬ ∀ᶠ n in (U : Filter ℕ), (fun k : s => z n k) ∈ W := by
  intro hw
  obtain ⟨f,hf₀,hker⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  let d (k : ℕ) : ℚ := if hk : k ∈ s then f (Pi.single (⟨k,hk⟩ : s) 1) else 0
  have hexp (y : s → ℚ) : f y = ∑ k : s, d k * y k := by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine sum_congr rfl fun k _ => ?_
    simp only [d, dite_eq_left k.property, Subtype.coe_eta, smul_eq_mul]
    rw [mul_comm]
    congr 2
    ext i
    simp [Pi.single_apply, eq_comm]
  have hd := hf d (hw.mono fun n hn => by
    have he := LinearMap.mem_ker.mp (hker hn)
    rw [hexp] at he
    rw [form, ← sum_coe_sort]
    exact he)
  exact hf₀ (LinearMap.ext fun y => by rw [hexp]; simp [hd])

/-- Apply the affine theorem with the same absolute values upstairs and
downstairs over the rationals. Only the forms change from place to place. -/
theorem integral_subspace {a b : ℕ} (hab : a.Coprime b) : IntegralSubspace a b := by
  intro U M w s i c C ε h0 hs hi hc hC hε _ hf hb
  have : Nontrivial (↥s) := by
    obtain ⟨k,hk,l,hl,hkl⟩ := hs
    exact ⟨⟨⟨k,hk⟩,⟨l,hl⟩,fun e => hkl (congrArg Subtype.val e)⟩⟩
  let L := systems (⟨0,h0⟩ : s) ⟨i,hi⟩ (fun j => c j) a
  have hli (v : AbsoluteValue ℚ ℝ) : LinearIndependent ℚ (L v) :=
    li_systems (⟨0,h0⟩ : s) ⟨i,hi⟩ (fun j => c j) hc a v
  obtain ⟨T,hT,hcov⟩ := exists_finset_submodule_of_integer_of_affineProd_le
    (K := ℚ) (F := ℚ) (ι := ↥s) (supportAt a ∪ supportAt b) (fun v => v)
    (fun _ => ⟨AbsoluteValue.ext fun _ => rfl⟩) (fun _ _ => ⟨AbsoluteValue.ext fun _ => rfl⟩)
    L (fun _ => hli _) (fun _ _ => hli _) (div_pos hε hC)
  let x (n : ℕ) (j : s) := (w n j : ℚ)
  by_contra h
  have hbad := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ W ∈ (T : Set (Submodule ℚ (s → ℚ))), x n ∈ W := by
    filter_upwards [hbad, coordinate_nonzero hf h0] with n hn hn'
    have hne : x n ≠ 0 := fun e => hn' (congrFun e ⟨0,h0⟩)
    have hheight : mulHeight (x n) ≤ exp (C * M n) := by
      apply (Rat.mulHeight_intCast_le_iSup (x := fun k : s => w n k) Rat.infinitePlace hne).trans
      refine ciSup_le fun j => ?_
      rw [Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
      exact hb _ _ j.property
    refine hcov (x n) hne (fun k => intCast_mem _ _) ?_
    have hsmall : exp (-(ε * M n)) ≤ mulHeight (x n) ^ (-(ε / C)) := by
      have hp : 0 < mulHeight (x n) := zero_lt_one.trans_le (one_le_mulHeight _)
      apply le_trans _ (rpow_le_rpow_of_nonpos hp hheight (neg_nonpos.mpr (div_pos hε hC).le))
      rw [← exp_mul]
      exact le_of_eq (congrArg exp (by field_simp))
    rw [show affineProd (supportAt a ∪ supportAt b) (fun v : AbsoluteValue ℚ ℝ => v) L (x n) =
        localProduct a b s i c (fun k => (w n k : ℚ)) from affine_eq hab h0 hi c (fun k => (w n k : ℚ))]
    exact (not_le.mp hn).le.trans hsmall
  obtain ⟨W,hW,hw⟩ := (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).mp hex
  exact avoid_space hf (hT _ hW) hw

theorem Base.coordinateSubspace (p : Base) : CoordinateSubspace p.a p.b :=
  clear_denominators p.cop p.hb (integral_subspace p.cop)

end LacunaryReturn
