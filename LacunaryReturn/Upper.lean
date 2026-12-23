module

public import LacunaryReturn.Divisor

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter Topology

private def cell (N : ℕ) (hN : 0 < N) (y : ℝ) : Fin N :=
  ⟨⌊Int.fract y * N⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity))).2
    (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one y) (show (0:ℝ) < N by positivity))⟩

private theorem same_cell {N : ℕ} {hN : 0 < N} {y z : ℝ}
    (h : cell N hN y = cell N hN z) : nearest (y - z) < 1 / N := by
  have hh : ⌊Int.fract y * N⌋₊ = ⌊Int.fract z * N⌋₊ := congrArg Fin.val h
  have h₁ := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg N : (0:ℝ) ≤ N))
  have h₂ := Nat.floor_le (mul_nonneg (Int.fract_nonneg z) (Nat.cast_nonneg N : (0:ℝ) ≤ N))
  have h₃ := Nat.lt_floor_add_one (Int.fract y * N)
  have h₄ := Nat.lt_floor_add_one (Int.fract z * N)
  rw [hh] at h₁ h₃
  refine (nearest_le _ (⌊y⌋ - ⌊z⌋)).trans_lt ?_
  rw [Int.cast_sub, show y - z - (↑⌊y⌋ - ↑⌊z⌋) = Int.fract y - Int.fract z by
    rw [Int.fract, Int.fract]; ring, lt_div_iff₀ (by positivity), ← abs_of_pos
      (by positivity : (0:ℝ) < N), ← abs_mul, abs_lt]
  constructor <;> linarith

private theorem shift_injective {N K : ℕ} (hN : 0 < N) (hK : K ≤ N) (y : ℝ) :
    Function.Injective (fun a : Fin K => cell N hN (y + a.val / (N:ℝ))) := by
  have go (a b : Fin K) (hab : a ≤ b)
      (h : cell N hN (y + b.val / (N:ℝ)) = cell N hN (y + a.val / (N:ℝ))) : a = b := by
    have e := same_cell h
    rw [add_sub_add_left_eq_sub, ← sub_div, ← Nat.cast_sub (Fin.le_def.mp hab)] at e
    have := Nat.eq_zero_of_dvd_of_lt (dvd_of_nearest_lt hN e) (by omega)
    omega
  intro a b h
  rcases le_total a b with hab | hab
  · exact go a b hab h.symm
  · exact (go b a hab h).symm

private theorem close_shifts {N K : ℕ} {hN : 0 < N} {y z : ℝ} (a b : Fin K)
    (h : cell N hN (y + a.val / (N:ℝ)) = cell N hN (z + b.val / (N:ℝ))) :
    nearest (y-z) < K / (N:ℝ) := by
  let w := y + a.val / (N:ℝ) - (z + b.val / (N:ℝ))
  have hw : |w - round w| < 1 / (N:ℝ) := same_cell h
  have ha : (a.val:ℝ) + 1 ≤ K := by exact_mod_cast a.isLt
  have hb : (b.val:ℝ) + 1 ≤ K := by exact_mod_cast b.isLt
  refine (nearest_le _ (round w)).trans_lt ?_
  have hN' : (0:ℝ) < N := by positivity
  rw [abs_lt] at hw
  generalize round w = l at hw ⊢
  unfold w at hw
  rw [abs_lt]
  have na := Nat.cast_nonneg (α := ℝ) a.val
  have nb := Nat.cast_nonneg (α := ℝ) b.val
  constructor <;> field_simp at hw ⊢ <;> linarith

/-- The finite grid version of packing translates of a cube on the torus.
Each multiple occupies K^r distinct cells of a grid of size N^r. -/
private theorem packing {N K m r : ℕ} (hN : 0 < N) (hK : K ≤ N)
    (hcount : N ^ r < (m + 1) * K ^ r) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ m ∧ ∀ i, nearest (n * y i) < K / (N:ℝ) := by
  let f : Fin (m + 1) × (Fin r → Fin K) → Fin r → Fin N := fun x i =>
    cell N hN (x.1.val * y i + (x.2 i).val / (N:ℝ))
  obtain ⟨⟨k,a⟩, ⟨l,b⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hcount)
  have hkl : k ≠ l := by
    intro h
    subst l
    exact hne (Prod.ext rfl (funext fun i => shift_injective hN hK (k.val * y i) (congrFun he i)))
  have go (k l : Fin (m + 1)) (a b : Fin r → Fin K) (hlt : k < l) (h : f (l,b) = f (k,a)) :
      ∃ n : ℕ, 0 < n ∧ n ≤ m ∧ ∀ i, nearest (n * y i) < K / (N:ℝ) := by
    refine ⟨l.val - k.val, Nat.sub_pos_of_lt hlt, by omega, fun i => ?_⟩
    rw [Nat.cast_sub (Fin.le_def.mp hlt.le), sub_mul]
    exact close_shifts (hN := hN) (b i) (a i) (congrFun h i)
  rcases lt_or_gt_of_ne hkl with h | h
  · exact go k l a b h he.symm
  · exact go l k b a h he

/-- Dirichlet's simultaneous approximation bound with a real size parameter. -/
theorem simultaneous_real_strict {r : ℕ} {S : ℝ} (hS : 1 ≤ S) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ S ^ r ∧ ∀ i, nearest (n * y i) < 1 / S := by
  let m := ⌊S ^ r⌋₊
  have hs : 0 < S := by linarith
  have ht : Tendsto (fun k : ℕ => (S + 1 / (k:ℝ)) ^ r) atTop (𝓝 (S ^ r)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add S).pow r
  obtain ⟨K, hK, hk⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_order.mp ht).2 _ (Nat.lt_floor_add_one (S ^ r)))).exists
  let N := ⌈S * K⌉₊
  have hN : S * K ≤ N := Nat.le_ceil _
  have hKN : K ≤ N := by exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg K) hS).trans hN
  have hn := hK.trans_le hKN
  have hcount : N ^ r < (m + 1) * K ^ r := by
    have hh : (N:ℝ) / K ≤ S + 1 / K := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ S * K)).le
    have hp := (pow_le_pow_left₀ (by positivity) hh r).trans_lt hk
    rw [div_pow, div_lt_iff₀ (by positivity)] at hp
    exact_mod_cast hp
  obtain ⟨n, hn', hm, he⟩ := packing hn hKN hcount y
  refine ⟨n, hn', (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity)), fun i => (he i).trans_le ?_⟩
  rw [div_le_div_iff₀ (by positivity) hs, one_mul, mul_comm]
  exact hN

theorem simultaneous_real {r : ℕ} {S : ℝ} (hS : 1 ≤ S) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ S ^ r ∧ ∀ i, nearest (n * y i) ≤ 1 / S := by
  obtain ⟨n,hn,hn',he⟩ := simultaneous_real_strict hS y
  exact ⟨n,hn,hn',fun i => (he i).le⟩

theorem simultaneous {N r : ℕ} (hN : 0 < N) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ^ r ∧ ∀ i, nearest (n * y i) ≤ 1 / N := by
  obtain ⟨n, hn, hn', he⟩ := simultaneous_real (S := N) (by exact_mod_cast hN) y
  exact ⟨n, hn, by exact_mod_cast hn', he⟩

theorem simultaneous_exp_exact {r : ℕ} {u : ℝ} (hu : 0 ≤ u) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ log n ≤ r * u ∧ ∀ i, nearest (n * y i) ≤ exp (-u) := by
  obtain ⟨n,hn,hn',he⟩ := simultaneous_real (one_le_exp_iff.mpr hu) y
  refine ⟨n, hn, ?_, fun i => by simpa [exp_neg, one_div] using he i⟩
  rwa [log_le_iff_le_exp (by positivity), exp_nat_mul]

theorem simultaneous_exp {r : ℕ} {u : ℝ} (hu : 1 ≤ u) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ log n ≤ r * u ∧ ∀ i, nearest (n * y i) ≤ exp (-(u - 1)) := by
  obtain ⟨n,hn,hn',he⟩ := simultaneous_exp_exact (by linarith : 0 ≤ u) y
  exact ⟨n,hn,hn',fun i => (he i).trans (exp_le_exp.mpr (by linarith))⟩

namespace Base
variable (p : Base) (G : Growth)

/-- Finite upper bound. The hypothesis tests precisely the first unused coordinate. -/
theorem upper_exact {r j : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (htail : scale G p.a j + (r + 1 : ℝ) * u ≤ (G.g:ℝ) ^ (j + (r+1)) * log p.x) :
    ∃ q : ℕ, Returns G p.x u q ∧ log q ≤ scale G p.a j + r * u := by
  let A := p.a ^ (G.g ^ j)
  obtain ⟨n, hn, hn', he⟩ := simultaneous_exp_exact hu
    (fun i : Fin r => coord G p.x A (j + (i.val + 1)))
  have ha := p.ha
  have hA : 0 < A := by unfold A; positivity
  have hq : 0 < A * n := by positivity
  have hb : log ((A * n : ℕ) : ℝ) ≤ scale G p.a j + r * u := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), log_power]
    exact add_le_add_right hn' _
  refine ⟨A * n, ⟨hq, fun i => ?_⟩, hb⟩
  by_cases hi : i ≤ j
  · rw [p.exact_prefix G (j := j) (dvd_mul_right _ n) hi]
    exact (exp_pos _).le
  by_cases hm : i < j + (r + 1)
  · have e := he ⟨i - j - 1, by omega⟩
    change nearest (n * coord G p.x A (j + (i - j - 1 + 1))) ≤ _ at e
    rw [show j + (i - j - 1 + 1) = i by omega, coord, ← mul_div_assoc, mul_comm (n : ℝ),
      ← Nat.cast_mul] at e
    exact e
  · have hx : 0 < p.x := by linarith [p.hx]
    refine (nearest_le_self (by unfold coord; positivity)).trans
      ((coord_tail G p.hx hq).2 ?_)
    exact le_trans (by linarith : log ((A * n : ℕ) : ℝ) + u ≤ (G.g:ℝ) ^ (j + (r+1)) * log p.x)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G.gt_one.le (le_of_not_gt hm))
        (log_pos p.hx).le)

theorem upper {r j : ℕ} {u : ℝ} (hu : 1 ≤ u)
    (htail : scale G p.a j + (r + 1 : ℝ) * u ≤ (G.g:ℝ) ^ (j + (r+1)) * log p.x) :
    ∃ q : ℕ, Returns G p.x (u - 1) q ∧ log q ≤ scale G p.a j + r * u := by
  obtain ⟨q,hq,h⟩ := p.upper_exact G (by linarith) htail
  exact ⟨q, ⟨hq.1,fun i => (hq.2 i).trans (exp_le_exp.mpr (by linarith))⟩, h⟩

end Base
end LacunaryReturn
