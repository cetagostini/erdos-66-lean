module

public import Mathlib
public import Erdos66.Counting

/-! # Cyclic convolution, wraparound and periodic lifts -/

@[expose] public section

namespace Erdos66

/-- The antidiagonal sum of a pair-weight function W : ℕ × ℕ → ℕ at n, summing W(a, b) over all
natural-number pairs (a, b) with a + b = n. -/
noncomputable def pairConv : (Prod ℕ ℕ → ℕ) → ℕ → ℕ :=
  fun (W : Prod ℕ ℕ → ℕ) (n : ℕ) => Finset.sum (Finset.HasAntidiagonal.antidiagonal n) W

/-- Any subset S of {0, ..., m} is the canonical integer lift of its residue image {u ∈ ZMod (m + 1)
| u.val ∈ S}. -/
theorem zmod_canonicalLift_iff :
    ∀ (m : ℕ), ∀ (S : Set ℕ), (∀ (x : ℕ), x ∈ S → x < m + 1) → ∀ (x : ℕ), x ∈ S ↔ x < m + 1 ∧
      (x : ZMod (m + 1)) ∈ Set.ofPred (fun (u : ZMod (m + 1)) => ZMod.val u ∈ S) := by
  intro m S hS x
  constructor
  · intro hx
    have hxlt : x < m + 1 := hS x hx
    constructor
    · exact hxlt
    · show ZMod.val (x : ZMod (m + 1)) ∈ S
      rw [ZMod.val_natCast_of_lt hxlt]
      exact hx
  · rintro ⟨hxlt, hxU⟩
    have hval : ZMod.val (x : ZMod (m + 1)) ∈ S := hxU
    rw [ZMod.val_natCast_of_lt hxlt] at hval
    exact hval

/-- For any subset S of {0, ..., m}, summing the indicator of {u ∈ ZMod (m + 1) | u.val ∈ S} over
all residues in ZMod (m + 1) equals Set.ncard S. -/
theorem zmod_indicator_sum_eq_ncard :
    ∀ (m : ℕ), ∀ (S : Set ℕ), (∀ (x : ℕ), x ∈ S → x < m + 1) →
      Finset.sum (Finset.univ : Finset (ZMod (m + 1))) (fun (u : ZMod (m + 1)) =>
      Set.indicator (Set.ofPred (fun (w : ZMod (m + 1)) =>
      ZMod.val w ∈ S)) (Function.const (ZMod (m + 1)) (1 : ℕ)) u) = Set.ncard S := by
  classical
  intro m S hS
  let U : Set (ZMod (m + 1)) := Set.ofPred (fun (w : ZMod (m + 1)) => ZMod.val w ∈ S)
  set F : Finset ℕ := Finset.filter (fun (x : ℕ) => x ∈ S) (Finset.range (m + 1))
  have hbij :
      Finset.sum (Finset.univ : Finset (ZMod (m + 1)))
        (fun (u : ZMod (m + 1)) => Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) u) =
      Finset.sum (Finset.range (m + 1)) (fun (x : ℕ) => if x ∈ S then (1 : ℕ) else 0) := by
    apply Finset.sum_nbij' (fun (u : ZMod (m + 1)) => ZMod.val u) (fun (x : ℕ) => (x : ZMod (m + 1)))
    · intro u hu
      exact Finset.mem_range.mpr (ZMod.val_lt u)
    · intro x hx
      exact Finset.mem_univ (x : ZMod (m + 1))
    · intro u hu
      exact ZMod.natCast_zmod_val u
    · intro x hx
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
    · intro u hu
      by_cases hmem : ZMod.val u ∈ S
      · have huU : u ∈ U := hmem
        simp [hmem, huU]
      · have huU : u ∉ U := hmem
        simp [hmem, huU]
  have hset : (F : Set ℕ) = S := by
    ext x
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hx => ⟨hS x hx, hx⟩⟩
  rw [hbij, Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset F, hset]

/-- Summing a function on ZMod (m + 1) along any block of m + 1 consecutive natural numbers [a, a +
m + 1) equals its full sum over ZMod (m + 1). -/
theorem zmod_Ico_sum_eq :
    ∀ (m : ℕ), ∀ (a : ℕ), ∀ (g : ZMod (m + 1) → ℕ), Finset.sum (Finset.Ico a (a + (m + 1))) (fun
      (x : ℕ) => g (x : ZMod (m + 1))) = Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g := by
  intro m a g
  apply Finset.sum_nbij'
    (fun (x : ℕ) => (x : ZMod (m + 1)))
    (fun (u : ZMod (m + 1)) => a + ZMod.val (u - (a : ZMod (m + 1))))
  · intro x hx
    exact Finset.mem_univ (x : ZMod (m + 1))
  · intro u hu
    exact Finset.mem_Ico.mpr
      ⟨Nat.le_add_right a (ZMod.val (u - (a : ZMod (m + 1)))),
       Nat.add_lt_add_left (ZMod.val_lt (u - (a : ZMod (m + 1)))) a⟩
  · intro x hx
    rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
    have hsub_cast : (x : ZMod (m + 1)) - (a : ZMod (m + 1)) = ((x - a : ℕ) : ZMod (m + 1)) :=
      (Nat.cast_sub hlo).symm
    rw [hsub_cast, ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro u hu
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    abel
  · intro x hx
    rfl

/-- If S is the canonical lift of a subset U of ZMod (m + 1) to {0, ..., m}, then for every natural
number a < m + 1 the indicator of S at a agrees with the indicator of U at the residue class of a.
-/
theorem indicatorOne_zmodLift_eq :
    ∀ (m : ℕ), ∀ (U : Set (ZMod (m + 1))), ∀ (S : Set ℕ), (∀ (x : ℕ), x ∈ S ↔ x < m + 1 ∧
      (x : ZMod (m + 1)) ∈ U) → ∀ (a : ℕ), a < m + 1 → indicatorOne S a =
      Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) (a : ZMod (m + 1)) := by
  intro m U S hS a ha
  by_cases h : (a : ZMod (m + 1)) ∈ U
  · have haS : a ∈ S := (hS a).mpr ⟨ha, h⟩
    simp only [indicatorOne, Set.indicator_of_mem haS, Set.indicator_of_mem h, Function.const_apply]
  · have haS : a ∉ S := fun hmem => h ((hS a).mp hmem).2
    simp only [indicatorOne, Set.indicator_of_notMem haS, Set.indicator_of_notMem h]

/-- The modulo-Q cyclic additive convolution of two subsets A and B of ℕ at v, equal to the sum of
their integer indicator convolutions at v and v + Q. -/
noncomputable def cycConv : ℕ → Set ℕ → Set ℕ → ℕ → ℕ :=
  fun (Q : ℕ) (A : Set ℕ) (B : Set ℕ) (v : ℕ) => sumConv (indicatorOne A) (indicatorOne B) v + sumConv
    (indicatorOne A) (indicatorOne B) (v + Q)

/-- When two sets S1 and S2 of natural numbers are contained in {0, ..., M - 1}, their additive
convolution at n equals the sum restricted to pairs (a, b) with a + b = n and a, b < M. -/
theorem sumConv_indicatorOne_filter_lt :
    ∀ (M : ℕ), ∀ (S1 : Set ℕ), (∀ (x : ℕ), x ∈ S1 → x < M) → ∀ (S2 : Set ℕ), (∀ (x : ℕ), x ∈ S2 →
      x < M) → ∀ (n : ℕ), sumConv (indicatorOne S1) (indicatorOne S2) n =
      Finset.sum (Finset.filter (fun (p : Prod ℕ ℕ) => Prod.fst p < M ∧
      Prod.snd p < M) (Finset.HasAntidiagonal.antidiagonal n)) (fun (p : Prod ℕ ℕ) =>
      indicatorOne S1 (Prod.fst p) * indicatorOne S2 (Prod.snd p)) := by
  intro M S1 hS1 S2 hS2 n
  -- Every nonzero summand lies in S1 × S2 and therefore has both coordinates strictly below M.
  unfold sumConv
  symm
  apply Finset.sum_filter_of_ne
  intro p hp hne
  have h1 : indicatorOne S1 (Prod.fst p) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : indicatorOne S2 (Prod.snd p) ≠ 0 := right_ne_zero_of_mul hne
  have hmem1 : Prod.fst p ∈ S1 := by
    by_contra hnot
    apply h1
    simp only [indicatorOne, Set.indicator_of_notMem hnot]
  have hmem2 : Prod.snd p ∈ S2 := by
    by_contra hnot
    apply h2
    simp only [indicatorOne, Set.indicator_of_notMem hnot]
  exact ⟨hS1 (Prod.fst p) hmem1, hS2 (Prod.snd p) hmem2⟩

/-- The modulo-Q cyclic antidiagonal sum of a pair-weight W at v, equal to pairConv W v + pairConv W
(v + Q). -/
noncomputable def cycPairConv : ℕ → (Prod ℕ ℕ → ℕ) → ℕ → ℕ :=
  fun (Q : ℕ) (W : Prod ℕ ℕ → ℕ) (v : ℕ) => pairConv W v + pairConv W (v + Q)

/-- When a pair-weight W vanishes whenever either coordinate is at least M, its antidiagonal sum at
n equals the sum restricted to pairs with both coordinates strictly less than M. -/
theorem pairConv_filter_lt :
    ∀ (M : ℕ), ∀ (W : Prod ℕ ℕ → ℕ), (∀ (p : Prod ℕ ℕ), W p ≠ 0 → Prod.fst p < M ∧ Prod.snd p < M) →
      ∀ (n : ℕ), pairConv W n = Finset.sum (Finset.filter (fun (p : Prod ℕ ℕ) => Prod.fst p < M ∧
      Prod.snd p < M) (Finset.HasAntidiagonal.antidiagonal n)) W := by
  intro M W hW n
  unfold pairConv
  symm
  exact Finset.sum_filter_of_ne (fun (p : Prod ℕ ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) (hne : W p ≠ 0) => hW p hne)

/-- Summing a nonnegative function g : ZMod (m + 1) → ℕ along any interval [a, a + N) lies between
⌊N / (m + 1)⌋ and ⌊N / (m + 1)⌋ + 1 times the full sum of g over ZMod (m + 1). -/
theorem zmod_Ico_periodic_bounds :
    ∀ (m : ℕ), ∀ (a : ℕ), ∀ (N : ℕ), ∀ (g : ZMod (m + 1) →
      ℕ), (N / (m + 1)) * Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g ≤
      Finset.sum (Finset.Ico a (a + N)) (fun (x : ℕ) => g (x : ZMod (m + 1))) ∧
      Finset.sum (Finset.Ico a (a + N)) (fun (x : ℕ) => g (x : ZMod (m + 1))) ≤
      (N / (m + 1) + 1) * Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g := by
  intro m a N g
  set S : ℕ := Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g
  -- First evaluate the sum over s full blocks of length m + 1.
  have hblocks : ∀ (s : ℕ),
      Finset.sum (Finset.Ico a (a + s * (m + 1))) (fun (x : ℕ) => g (x : ZMod (m + 1))) = s * S := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hle1 : a ≤ a + s * (m + 1) := Nat.le_add_right a (s * (m + 1))
      have hle2 : a + s * (m + 1) ≤ a + (s + 1) * (m + 1) := by nlinarith
      have hsplit := (Finset.sum_Ico_consecutive (fun (x : ℕ) => g (x : ZMod (m + 1))) hle1 hle2).symm
      rw [hsplit, ih]
      have hrew : a + (s + 1) * (m + 1) = (a + s * (m + 1)) + (m + 1) := by ring
      rw [hrew, zmod_Ico_sum_eq m (a + s * (m + 1)) g]
      change s * S + S = (s + 1) * S
      ring
  set s : ℕ := N / (m + 1)
  set t : ℕ := N % (m + 1)
  have ht_lt : t < m + 1 := Nat.mod_lt N (Nat.succ_pos m)
  have hN_eq : s * (m + 1) + t = N := by
    rw [mul_comm]
    exact Nat.div_add_mod N (m + 1)
  have hle1 : a ≤ a + s * (m + 1) := Nat.le_add_right a (s * (m + 1))
  have hle2 : a + s * (m + 1) ≤ a + N := by omega
  have hsplit := (Finset.sum_Ico_consecutive (fun (x : ℕ) => g (x : ZMod (m + 1))) hle1 hle2).symm
  rw [hsplit, hblocks s]
  constructor
  · exact Nat.le_add_right (s * S)
      (Finset.sum (Finset.Ico (a + s * (m + 1)) (a + N)) (fun (x : ℕ) => g (x : ZMod (m + 1))))
  · have hsub : Finset.Ico (a + s * (m + 1)) (a + N) ⊆ Finset.Ico (a + s * (m + 1)) ((a + s * (m + 1)) + (m + 1)) := by
      intro x hx
      rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
      exact Finset.mem_Ico.mpr ⟨hlo, by omega⟩
    have htail :
        Finset.sum (Finset.Ico (a + s * (m + 1)) (a + N)) (fun (x : ℕ) => g (x : ZMod (m + 1))) ≤ S := by
      calc
        Finset.sum (Finset.Ico (a + s * (m + 1)) (a + N)) (fun (x : ℕ) => g (x : ZMod (m + 1)))
          ≤ Finset.sum (Finset.Ico (a + s * (m + 1)) ((a + s * (m + 1)) + (m + 1))) (fun (x : ℕ) => g (x : ZMod (m + 1))) :=
          Finset.sum_le_sum_of_subset hsub
        _ = S := zmod_Ico_sum_eq m (a + s * (m + 1)) g
    calc
      s * S + Finset.sum (Finset.Ico (a + s * (m + 1)) (a + N)) (fun (x : ℕ) => g (x : ZMod (m + 1)))
        ≤ s * S + S := Nat.add_le_add_left htail (s * S)
      _ = (s + 1) * S := by ring

/-- For canonical integer lifts S1 and S2 of subsets U and V of ZMod (m + 1) and any r < m + 1, the
integer convolution of S1 and S2 at r equals the modular convolution of U and V at r restricted to
residues whose canonical representatives sum to less than m + 1. -/
theorem sumConv_zmod_carry_zero :
    ∀ (m : ℕ), ∀ (U : Set (ZMod (m + 1))), ∀ (V : Set (ZMod (m + 1))),
      ∀ (S1 : Set ℕ), (∀ (x : ℕ), x ∈ S1 ↔ x < m + 1 ∧ (x : ZMod (m + 1)) ∈ U) →
      ∀ (S2 : Set ℕ), (∀ (x : ℕ), x ∈ S2 ↔ x < m + 1 ∧ (x : ZMod (m + 1)) ∈ V) → ∀ (r : ℕ), r < m + 1 →
      sumConv (indicatorOne S1) (indicatorOne S2) r = Finset.sum (Finset.filter (fun (u : ZMod
      (m + 1)) => ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) < m + 1) (Finset.univ : Finset (ZMod
      (m + 1)))) (fun (u : ZMod (m + 1)) => Set.indicator U (Function.const (ZMod (m + 1))
      (1 : ℕ)) u * Set.indicator V (Function.const (ZMod (m + 1)) (1 : ℕ)) ((r : ZMod (m + 1)) - u)) :=
      by
  intro m U V S1 hS1 S2 hS2 r hr
  unfold sumConv
  -- On antidiagonal r, casting to ZMod (m + 1) identifies r - a with b.
  have hsub :
      ∀ (p : Prod ℕ ℕ), p ∈ Finset.HasAntidiagonal.antidiagonal r →
        (r : ZMod (m + 1)) - ((Prod.fst p : ℕ) : ZMod (m + 1)) = ((Prod.snd p : ℕ) : ZMod (m + 1)) := by
    intro p hp
    have hsum : Prod.fst p + Prod.snd p = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hcast :
        ((Prod.fst p : ℕ) : ZMod (m + 1)) + ((Prod.snd p : ℕ) : ZMod (m + 1)) = (r : ZMod (m + 1)) := by
      rw [← Nat.cast_add, hsum]
    exact (eq_sub_of_add_eq' hcast).symm
  -- Match antidiagonal r with no-carry residues u in ZMod (m + 1) via (a, b) |-> (a : ZMod (m + 1)).
  apply Finset.sum_nbij'
    (fun (p : Prod ℕ ℕ) => ((Prod.fst p : ℕ) : ZMod (m + 1)))
    (fun (u : ZMod (m + 1)) => (ZMod.val u, ZMod.val ((r : ZMod (m + 1)) - u)))
  · intro p hp
    have hsum : Prod.fst p + Prod.snd p = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have ha : Prod.fst p < m + 1 := by omega
    have hb : Prod.snd p < m + 1 := by omega
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ ((Prod.fst p : ℕ) : ZMod (m + 1))
    · rw [hsub p hp, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb, hsum]
      exact hr
  · intro u hu
    have hlt : ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) < m + 1 := (Finset.mem_filter.mp hu).2
    have hcast : ((ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) : ℕ) : ZMod (m + 1)) =
        (r : ZMod (m + 1)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hr] at hval
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hval
  · intro p hp
    have hsum : Prod.fst p + Prod.snd p = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have ha : Prod.fst p < m + 1 := by omega
    have hb : Prod.snd p < m + 1 := by omega
    exact Prod.ext (ZMod.val_natCast_of_lt ha) (by rw [hsub p hp, ZMod.val_natCast_of_lt hb])
  · intro u hu
    exact ZMod.natCast_zmod_val u
  · intro p hp
    have hsum : Prod.fst p + Prod.snd p = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have ha : Prod.fst p < m + 1 := by omega
    have hb : Prod.snd p < m + 1 := by omega
    rw [indicatorOne_zmodLift_eq m U S1 hS1 (Prod.fst p) ha,
        indicatorOne_zmodLift_eq m V S2 hS2 (Prod.snd p) hb,
        hsub p hp]

/-- For canonical integer lifts S1 and S2 of subsets U and V of ZMod (m + 1) and any r < m + 1, the
integer convolution of S1 and S2 at r + (m + 1) equals the modular convolution of U and V at r
restricted to residues whose canonical representatives sum to at least m + 1. -/
theorem sumConv_zmod_carry_one :
    ∀ (m : ℕ), ∀ (U : Set (ZMod (m + 1))), ∀ (V : Set (ZMod (m + 1))),
      ∀ (S1 : Set ℕ), (∀ (x : ℕ), x ∈ S1 ↔ x < m + 1 ∧ (x : ZMod (m + 1)) ∈ U) →
      ∀ (S2 : Set ℕ), (∀ (x : ℕ), x ∈ S2 ↔ x < m + 1 ∧ (x : ZMod (m + 1)) ∈ V) → ∀ (r : ℕ), r < m + 1 →
      sumConv (indicatorOne S1) (indicatorOne S2) (r + (m + 1)) =
      Finset.sum (Finset.filter (fun (u : ZMod (m + 1)) => m + 1 ≤
      ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u)) (Finset.univ : Finset (ZMod (m + 1)))) (fun
      (u : ZMod (m + 1)) => Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) u * Set.indicator V
      (Function.const (ZMod (m + 1)) (1 : ℕ)) ((r : ZMod (m + 1)) - u)) := by
  intro m U V S1 hS1 S2 hS2 r hr
  -- First restrict antidiagonal (r + (m + 1)) to pairs with both coordinates strictly below m + 1.
  have hlt1 : ∀ (x : ℕ), x ∈ S1 → x < m + 1 := fun x hx => ((hS1 x).mp hx).1
  have hlt2 : ∀ (x : ℕ), x ∈ S2 → x < m + 1 := fun x hx => ((hS2 x).mp hx).1
  rw [sumConv_indicatorOne_filter_lt (m + 1) S1 hlt1 S2 hlt2 (r + (m + 1))]
  -- On antidiagonal (r + (m + 1)), casting to ZMod (m + 1) identifies r - a with b.
  have hsub :
      ∀ (p : Prod ℕ ℕ), p ∈ Finset.HasAntidiagonal.antidiagonal (r + (m + 1)) →
        (r : ZMod (m + 1)) - ((Prod.fst p : ℕ) : ZMod (m + 1)) = ((Prod.snd p : ℕ) : ZMod (m + 1)) := by
    intro p hp
    have hsum : Prod.fst p + Prod.snd p = r + (m + 1) := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hcast :
        ((Prod.fst p : ℕ) : ZMod (m + 1)) + ((Prod.snd p : ℕ) : ZMod (m + 1)) = (r : ZMod (m + 1)) := by
      rw [← Nat.cast_add, hsum, Nat.cast_add, ZMod.natCast_self, add_zero]
    exact (eq_sub_of_add_eq' hcast).symm
  -- Match carry-1 bounded pairs with wraparound residues u in ZMod (m + 1).
  apply Finset.sum_nbij'
    (fun (p : Prod ℕ ℕ) => ((Prod.fst p : ℕ) : ZMod (m + 1)))
    (fun (u : ZMod (m + 1)) => (ZMod.val u, ZMod.val ((r : ZMod (m + 1)) - u)))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_anti, ⟨ha, hb⟩⟩
    have hsum : Prod.fst p + Prod.snd p = r + (m + 1) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hp_anti
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ ((Prod.fst p : ℕ) : ZMod (m + 1))
    · rw [hsub p hp_anti, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb, hsum]
      omega
  · intro u hu
    have hge : m + 1 ≤ ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) := (Finset.mem_filter.mp hu).2
    have hlt_u : ZMod.val u < m + 1 := ZMod.val_lt u
    have hlt_v : ZMod.val ((r : ZMod (m + 1)) - u) < m + 1 := ZMod.val_lt ((r : ZMod (m + 1)) - u)
    have hdiff_lt : ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) - (m + 1) < m + 1 := by omega
    have hcast :
        ((ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) - (m + 1) : ℕ) : ZMod (m + 1)) =
        (r : ZMod (m + 1)) := by
      have hadd : (ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) - (m + 1)) + (m + 1) =
          ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) := Nat.sub_add_cancel hge
      have hcast_add :
          ((ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) - (m + 1) : ℕ) : ZMod (m + 1)) +
          ((m + 1 : ℕ) : ZMod (m + 1)) =
          (r : ZMod (m + 1)) := by
        rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
      rw [ZMod.natCast_self, add_zero] at hcast_add
      exact hcast_add
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hdiff_lt, ZMod.val_natCast_of_lt hr] at hval
    have hsum : ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) = r + (m + 1) := by omega
    exact Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum, ⟨hlt_u, hlt_v⟩⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_anti, ⟨ha, hb⟩⟩
    exact Prod.ext (ZMod.val_natCast_of_lt ha) (by rw [hsub p hp_anti, ZMod.val_natCast_of_lt hb])
  · intro u hu
    exact ZMod.natCast_zmod_val u
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_anti, ⟨ha, hb⟩⟩
    rw [indicatorOne_zmodLift_eq m U S1 hS1 (Prod.fst p) ha,
        indicatorOne_zmodLift_eq m V S2 hS2 (Prod.snd p) hb,
        hsub p hp_anti]

/-- For q ≥ 1, any Q : ℕ, and a subset D0 ⊆ [0, q) lifted periodically to D = {x < Q | x % q ∈ D0},
the cardinality of D lies between ⌊Q / q⌋ * |D0| and (⌊Q / q⌋ + 1) * |D0|. -/
theorem periodic_lift_ncard_bounds :
    ∀ (q : ℕ), 1 ≤ q → ∀ (Q : ℕ), ∀ (D0 : Set ℕ), (∀ (x : ℕ), x ∈ D0 → x < q) →
      ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) → (Q / q) * Set.ncard D0 ≤ Set.ncard D ∧
      Set.ncard D ≤ (Q / q + 1) * Set.ncard D0 := by
  classical
  intro q hq Q D0 hD0 D hD
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let U : Set (ZMod (m + 1)) := Set.ofPred (fun (u : ZMod (m + 1)) => ZMod.val u ∈ D0)
  let g : ZMod (m + 1) → ℕ := Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ))
  -- Identify |D0| with the sum of g over ZMod (m + 1) and |D| with the sum of g along [0, Q).
  have hcardD0 : Set.ncard D0 = Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g :=
    (zmod_indicator_sum_eq_ncard m D0 hD0).symm
  have hcardD : Set.ncard D = Finset.sum (Finset.Ico 0 (0 + Q)) (fun (x : ℕ) => g (x : ZMod (m + 1))) := by
    set F : Finset ℕ := Finset.filter (fun (x : ℕ) => x ∈ D) (Finset.Ico 0 Q)
    have hset : (F : Set ℕ) = D := by
      ext x
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun h => h.2, fun hx => ⟨⟨Nat.zero_le x, ((hD x).mp hx).1⟩, hx⟩⟩
    rw [← hset, Set.ncard_coe_finset, zero_add]
    have hsum :
        Finset.sum (Finset.Ico 0 Q) (fun (x : ℕ) => g (x : ZMod (m + 1))) =
        Finset.sum (Finset.Ico 0 Q) (fun (x : ℕ) => if x ∈ D then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxlt : x < Q := (Finset.mem_Ico.mp hx).2
      have hmem_iff : (x : ZMod (m + 1)) ∈ U ↔ x ∈ D := by
        show ZMod.val (x : ZMod (m + 1)) ∈ D0 ↔ x ∈ D
        rw [ZMod.val_natCast, hD x]
        exact ⟨fun h => ⟨hxlt, h⟩, fun h => h.2⟩
      by_cases hxD : x ∈ D
      · have hxU : (x : ZMod (m + 1)) ∈ U := hmem_iff.mpr hxD
        simp [g, hxD, hxU]
      · have hxU : (x : ZMod (m + 1)) ∉ U := fun h => hxD (hmem_iff.mp h)
        simp [g, hxD, hxU]
    rw [hsum, Finset.sum_boole, Nat.cast_id]
  rw [hcardD0, hcardD]
  exact zmod_Ico_periodic_bounds m 0 Q g

/-- For canonical integer lifts S1 and S2 of subsets U and V of ZMod (m + 1) and any r < m + 1, the
sum of the integer convolutions of S1 and S2 at r and at r + (m + 1) equals the modular convolution
of U and V in ZMod (m + 1) at r. -/
theorem sumConv_zmod_split :
    ∀ (m : ℕ), ∀ (U : Set (ZMod (m + 1))), ∀ (V : Set (ZMod (m + 1))),
      ∀ (S1 : Set ℕ), (∀ (x : ℕ), x ∈ S1 ↔ x < m + 1 ∧ (x : ZMod (m + 1)) ∈ U) →
      ∀ (S2 : Set ℕ), (∀ (x : ℕ), x ∈ S2 ↔ x < m + 1 ∧ (x : ZMod (m + 1)) ∈ V) → ∀ (r : ℕ), r < m + 1 →
      sumConv (indicatorOne S1) (indicatorOne S2) r + sumConv (indicatorOne S1) (indicatorOne S2) (r +
      (m + 1)) = Finset.sum (Finset.univ : Finset (ZMod (m + 1))) (fun (u : ZMod (m + 1)) =>
      Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) u * Set.indicator V (Function.const (ZMod
      (m + 1)) (1 : ℕ)) ((r : ZMod (m + 1)) - u)) := by
  intro m U V S1 hS1 S2 hS2 r hr
  rw [sumConv_zmod_carry_zero m U V S1 hS1 S2 hS2 r hr,
      sumConv_zmod_carry_one m U V S1 hS1 S2 hS2 r hr]
  -- Recombine the no-carry and wraparound partitions of ZMod (m + 1).
  have hnot :
      Finset.filter
        (fun (u : ZMod (m + 1)) => m + 1 ≤ ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u))
        (Finset.univ : Finset (ZMod (m + 1))) =
      Finset.filter
        (fun (u : ZMod (m + 1)) => ¬(ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) < m + 1))
        (Finset.univ : Finset (ZMod (m + 1))) := by
    apply Finset.filter_congr
    intro u hu
    exact Nat.not_lt.symm
  rw [hnot]
  exact Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (ZMod (m + 1)))
    (fun (u : ZMod (m + 1)) => ZMod.val u + ZMod.val ((r : ZMod (m + 1)) - u) < m + 1)
    (fun (u : ZMod (m + 1)) =>
      Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) u *
      Set.indicator V (Function.const (ZMod (m + 1)) (1 : ℕ)) ((r : ZMod (m + 1)) - u))

/-- For q ≥ 1 and periodic lifts D, E on [0, Q) of D0, E0 ⊆ [0, q), the carry-1 convolution of D and
E at v + Q (for v < Q) lies between ⌊(Q - (v + 1)) / q⌋ and ⌊(Q - (v + 1)) / q⌋ + 1 times cycConv q
D0 E0 ((v + Q) % q). -/
theorem periodic_lift_carry_one_bounds :
    ∀ (q : ℕ), 1 ≤ q → ∀ (Q : ℕ), ∀ (D0 : Set ℕ), (∀ (x : ℕ), x ∈ D0 → x < q) →
      ∀ (E0 : Set ℕ), (∀ (x : ℕ), x ∈ E0 → x < q) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧
      x % q ∈ D0) → ∀ (E : Set ℕ), (∀ (x : ℕ), x ∈ E ↔ x < Q ∧ x % q ∈ E0) → ∀ (v : ℕ), v < Q →
      ((Q - (v + 1)) / q) * cycConv q D0 E0 ((v + Q) % q) ≤
      sumConv (indicatorOne D) (indicatorOne E) (v + Q) ∧
      sumConv (indicatorOne D) (indicatorOne E) (v + Q) ≤
      ((Q - (v + 1)) / q + 1) * cycConv q D0 E0 ((v + Q) % q) := by
  intro q hq Q D0 hD0 E0 hE0 D hD E hE v hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let U : Set (ZMod (m + 1)) := Set.ofPred (fun (u : ZMod (m + 1)) => ZMod.val u ∈ D0)
  let V : Set (ZMod (m + 1)) := Set.ofPred (fun (u : ZMod (m + 1)) => ZMod.val u ∈ E0)
  let g : ZMod (m + 1) → ℕ := fun (u : ZMod (m + 1)) =>
    Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) u *
    Set.indicator V (Function.const (ZMod (m + 1)) (1 : ℕ)) ((((v + Q) % (m + 1) : ℕ) : ZMod (m + 1)) - u)
  have hcyc : cycConv (m + 1) D0 E0 ((v + Q) % (m + 1)) = Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g := by
    unfold cycConv
    exact sumConv_zmod_split m U V D0 (zmod_canonicalLift_iff m D0 hD0) E0 (zmod_canonicalLift_iff m E0 hE0)
      ((v + Q) % (m + 1)) (Nat.mod_lt (v + Q) (Nat.succ_pos m))
  -- Filter antidiagonal (v + Q) to coordinates < Q, then reindex onto [v + 1, Q).
  have hsum :
      sumConv (indicatorOne D) (indicatorOne E) (v + Q) =
      Finset.sum (Finset.Ico (v + 1) ((v + 1) + (Q - (v + 1)))) (fun (x : ℕ) => g (x : ZMod (m + 1))) := by
    rw [sumConv_indicatorOne_filter_lt Q D (fun x hx => ((hD x).mp hx).1) E (fun x hx => ((hE x).mp hx).1) (v + Q)]
    apply Finset.sum_nbij' (fun (p : Prod ℕ ℕ) => Prod.fst p) (fun (x : ℕ) => Prod.mk x (v + Q - x))
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_anti, ⟨hxlt, hylt⟩⟩
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_anti
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro x hx
      rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ⟨by omega, by omega⟩⟩
    · intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      exact Prod.ext rfl (by omega)
    · intro x hx
      rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_anti, ⟨hxlt, hylt⟩⟩
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_anti
      have h1 : indicatorOne D (Prod.fst p) = Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) ((Prod.fst p : ℕ) : ZMod (m + 1)) := by
        have hiff : Prod.fst p ∈ D ↔ ((Prod.fst p : ℕ) : ZMod (m + 1)) ∈ U := by
          show Prod.fst p ∈ D ↔ ZMod.val ((Prod.fst p : ℕ) : ZMod (m + 1)) ∈ D0
          rw [ZMod.val_natCast, hD (Prod.fst p)]
          exact ⟨fun h => h.2, fun h => ⟨hxlt, h⟩⟩
        by_cases hmem : Prod.fst p ∈ D
        · simp [indicatorOne, hmem, hiff.mp hmem]
        · simp [indicatorOne, hmem, show ((Prod.fst p : ℕ) : ZMod (m + 1)) ∉ U from fun h => hmem (hiff.mpr h)]
      have hy_cast : ((Prod.snd p : ℕ) : ZMod (m + 1)) = (((v + Q) % (m + 1) : ℕ) : ZMod (m + 1)) - ((Prod.fst p : ℕ) : ZMod (m + 1)) := by
        have hmod : (((v + Q) % (m + 1) : ℕ) : ZMod (m + 1)) = ((v + Q : ℕ) : ZMod (m + 1)) :=
          ZMod.natCast_mod (v + Q) (m + 1)
        rw [hmod, ← hsum, Nat.cast_add]
        abel
      have h2 : indicatorOne E (Prod.snd p) =
          Set.indicator V (Function.const (ZMod (m + 1)) (1 : ℕ))
            ((((v + Q) % (m + 1) : ℕ) : ZMod (m + 1)) - ((Prod.fst p : ℕ) : ZMod (m + 1))) := by
        rw [← hy_cast]
        have hiff : Prod.snd p ∈ E ↔ ((Prod.snd p : ℕ) : ZMod (m + 1)) ∈ V := by
          show Prod.snd p ∈ E ↔ ZMod.val ((Prod.snd p : ℕ) : ZMod (m + 1)) ∈ E0
          rw [ZMod.val_natCast, hE (Prod.snd p)]
          exact ⟨fun h => h.2, fun h => ⟨hylt, h⟩⟩
        by_cases hmem : Prod.snd p ∈ E
        · simp [indicatorOne, hmem, hiff.mp hmem]
        · simp [indicatorOne, hmem, show ((Prod.snd p : ℕ) : ZMod (m + 1)) ∉ V from fun h => hmem (hiff.mpr h)]
      dsimp only [g]
      rw [h1, h2]
  rw [hcyc, hsum]
  exact zmod_Ico_periodic_bounds m (v + 1) (Q - (v + 1)) g

/-- For q ≥ 1 and periodic lifts D, E on [0, Q) of D0, E0 ⊆ [0, q), the carry-0 convolution of D and
E at any v < Q lies between ⌊(v + 1) / q⌋ and ⌊(v + 1) / q⌋ + 1 times cycConv q D0 E0 (v % q). -/
theorem periodic_lift_carry_zero_bounds :
    ∀ (q : ℕ), 1 ≤ q → ∀ (Q : ℕ), ∀ (D0 : Set ℕ), (∀ (x : ℕ), x ∈ D0 → x < q) →
      ∀ (E0 : Set ℕ), (∀ (x : ℕ), x ∈ E0 → x < q) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧
      x % q ∈ D0) → ∀ (E : Set ℕ), (∀ (x : ℕ), x ∈ E ↔ x < Q ∧ x % q ∈ E0) → ∀ (v : ℕ), v < Q →
      ((v + 1) / q) * cycConv q D0 E0 (v % q) ≤ sumConv (indicatorOne D) (indicatorOne E) v ∧
      sumConv (indicatorOne D) (indicatorOne E) v ≤ ((v + 1) / q + 1) * cycConv q D0 E0 (v % q) := by
  intro q hq Q D0 hD0 E0 hE0 D hD E hE v hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let U : Set (ZMod (m + 1)) := Set.ofPred (fun (u : ZMod (m + 1)) => ZMod.val u ∈ D0)
  let V : Set (ZMod (m + 1)) := Set.ofPred (fun (u : ZMod (m + 1)) => ZMod.val u ∈ E0)
  let g : ZMod (m + 1) → ℕ := fun (u : ZMod (m + 1)) =>
    Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) u *
    Set.indicator V (Function.const (ZMod (m + 1)) (1 : ℕ)) (((v % (m + 1) : ℕ) : ZMod (m + 1)) - u)
  -- Express cycConv (m + 1) D0 E0 (v % (m + 1)) as the full ZMod sum of g.
  have hcyc : cycConv (m + 1) D0 E0 (v % (m + 1)) = Finset.sum (Finset.univ : Finset (ZMod (m + 1))) g := by
    unfold cycConv
    exact sumConv_zmod_split m U V D0 (zmod_canonicalLift_iff m D0 hD0) E0 (zmod_canonicalLift_iff m E0 hE0)
      (v % (m + 1)) (Nat.mod_lt v (Nat.succ_pos m))
  -- Reindex the antidiagonal sum at v onto Finset.Ico 0 (0 + (v + 1)).
  have hsum :
      sumConv (indicatorOne D) (indicatorOne E) v =
      Finset.sum (Finset.Ico 0 (0 + (v + 1))) (fun (x : ℕ) => g (x : ZMod (m + 1))) := by
    unfold sumConv
    apply Finset.sum_nbij' (fun (p : Prod ℕ ℕ) => Prod.fst p) (fun (x : ℕ) => Prod.mk x (v - x))
    · intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le (Prod.fst p), by omega⟩
    · intro x hx
      have hx_hi : x < v + 1 := by
        have hmem := (Finset.mem_Ico.mp hx).2
        omega
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    · intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact Prod.ext rfl (by omega)
    · intro x hx
      rfl
    · intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hxlt : Prod.fst p < Q := by omega
      have hylt : Prod.snd p < Q := by omega
      have h1 : indicatorOne D (Prod.fst p) = Set.indicator U (Function.const (ZMod (m + 1)) (1 : ℕ)) ((Prod.fst p : ℕ) : ZMod (m + 1)) := by
        have hiff : Prod.fst p ∈ D ↔ ((Prod.fst p : ℕ) : ZMod (m + 1)) ∈ U := by
          show Prod.fst p ∈ D ↔ ZMod.val ((Prod.fst p : ℕ) : ZMod (m + 1)) ∈ D0
          rw [ZMod.val_natCast, hD (Prod.fst p)]
          exact ⟨fun h => h.2, fun h => ⟨hxlt, h⟩⟩
        by_cases hmem : Prod.fst p ∈ D
        · simp [indicatorOne, hmem, hiff.mp hmem]
        · simp [indicatorOne, hmem, show ((Prod.fst p : ℕ) : ZMod (m + 1)) ∉ U from fun h => hmem (hiff.mpr h)]
      have hy_cast : ((Prod.snd p : ℕ) : ZMod (m + 1)) = ((v % (m + 1) : ℕ) : ZMod (m + 1)) - ((Prod.fst p : ℕ) : ZMod (m + 1)) := by
        have hmod : ((v % (m + 1) : ℕ) : ZMod (m + 1)) = (v : ZMod (m + 1)) := ZMod.natCast_mod v (m + 1)
        rw [hmod, ← hsum, Nat.cast_add]
        abel
      have h2 : indicatorOne E (Prod.snd p) =
          Set.indicator V (Function.const (ZMod (m + 1)) (1 : ℕ))
            (((v % (m + 1) : ℕ) : ZMod (m + 1)) - ((Prod.fst p : ℕ) : ZMod (m + 1))) := by
        rw [← hy_cast]
        have hiff : Prod.snd p ∈ E ↔ ((Prod.snd p : ℕ) : ZMod (m + 1)) ∈ V := by
          show Prod.snd p ∈ E ↔ ZMod.val ((Prod.snd p : ℕ) : ZMod (m + 1)) ∈ E0
          rw [ZMod.val_natCast, hE (Prod.snd p)]
          exact ⟨fun h => h.2, fun h => ⟨hylt, h⟩⟩
        by_cases hmem : Prod.snd p ∈ E
        · simp [indicatorOne, hmem, hiff.mp hmem]
        · simp [indicatorOne, hmem, show ((Prod.snd p : ℕ) : ZMod (m + 1)) ∉ V from fun h => hmem (hiff.mpr h)]
      dsimp only [g]
      rw [h1, h2]
  rw [hcyc, hsum]
  exact zmod_Ico_periodic_bounds m 0 (v + 1) g

/-- For q ≥ 1, Q ≥ 3 * q, and periodic lifts D, E on [0, Q) of D0, E0 ⊆ [0, q) with uniform cyclic
convolution bounds 0 ≤ L0 ≤ cycConv q D0 E0 r ≤ U0, every v < Q satisfies (⌊Q / q⌋ - 1) * L0 ≤
cycConv Q D E v ≤ (⌊Q / q⌋ + 2) * U0. -/
theorem periodic_lift_cycConv_bounds :
    ∀ (q : ℕ), 1 ≤ q → ∀ (Q : ℕ), 3 * q ≤ Q → ∀ (D0 : Set ℕ), (∀ (x : ℕ), x ∈ D0 → x < q) →
      ∀ (E0 : Set ℕ), (∀ (x : ℕ), x ∈ E0 → x < q) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧
      x % q ∈ D0) → ∀ (E : Set ℕ), (∀ (x : ℕ), x ∈ E ↔ x < Q ∧ x % q ∈ E0) → ∀ (L0 : ℝ), (0 : ℝ) ≤ L0 →
      ∀ (U0 : ℝ), (∀ (r : ℕ), r < q → L0 ≤ (cycConv q D0 E0 r : ℝ) ∧ (cycConv q D0 E0 r : ℝ) ≤ U0) →
      ∀ (v : ℕ), v < Q → ((Q / q - 1 : ℕ) : ℝ) * L0 ≤ (cycConv Q D E v : ℝ) ∧
      (cycConv Q D E v : ℝ) ≤ ((Q / q + 2 : ℕ) : ℝ) * U0 := by
  intro q hq Q hQ D0 hD0 E0 hE0 D hD E hE L0 hL0 U0 hLU v hv
  have h0 := periodic_lift_carry_zero_bounds q hq Q D0 hD0 E0 hE0 D hD E hE v hv
  have h1 := periodic_lift_carry_one_bounds q hq Q D0 hD0 E0 hE0 D hD E hE v hv
  set m0 : ℕ := (v + 1) / q
  set m1 : ℕ := (Q - (v + 1)) / q
  -- Compare m0 + m1 with Q / q via Euclidean division of v + 1, Q - (v + 1), and Q by q.
  have hquot : Q / q - 1 ≤ m0 + m1 ∧ m0 + m1 ≤ Q / q := by
    have hdm0 : q * m0 + (v + 1) % q = v + 1 := Nat.div_add_mod (v + 1) q
    have hdm1 : q * m1 + (Q - (v + 1)) % q = Q - (v + 1) := Nat.div_add_mod (Q - (v + 1)) q
    have hdmQ : q * (Q / q) + Q % q = Q := Nat.div_add_mod Q q
    have hr0 : (v + 1) % q < q := Nat.mod_lt (v + 1) (by omega)
    have hr1 : (Q - (v + 1)) % q < q := Nat.mod_lt (Q - (v + 1)) (by omega)
    have hrQ : Q % q < q := Nat.mod_lt Q (by omega)
    have hsumQ : (v + 1) + (Q - (v + 1)) = Q := by omega
    have hQdiv : 1 ≤ Q / q := by
      have h3 : 3 ≤ Q / q := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        linarith
      omega
    constructor
    · by_contra hlt
      have hle : m0 + m1 + 2 ≤ Q / q := by omega
      have hmul : q * m0 + q * m1 + 2 * q ≤ q * (Q / q) := by
        calc
          q * m0 + q * m1 + 2 * q = q * (m0 + m1 + 2) := by ring
          _ ≤ q * (Q / q) := Nat.mul_le_mul_left q hle
      omega
    · by_contra hgt
      have hge : Q / q + 1 ≤ m0 + m1 := by omega
      have hmul : q * (Q / q) + q ≤ q * m0 + q * m1 := by
        calc
          q * (Q / q) + q = q * (Q / q + 1) := by ring
          _ ≤ q * (m0 + m1) := Nat.mul_le_mul_left q hge
          _ = q * m0 + q * m1 := by ring
      omega
  have hU0_nonneg : (0 : ℝ) ≤ U0 := by
    have hzero := hLU 0 (by omega)
    linarith
  have hB0 := hLU (v % q) (Nat.mod_lt v (by omega))
  have hB1 := hLU ((v + Q) % q) (Nat.mod_lt (v + Q) (by omega))
  have h0_loR : (m0 : ℝ) * (cycConv q D0 E0 (v % q) : ℝ) ≤ (sumConv (indicatorOne D) (indicatorOne E) v : ℝ) := by
    exact_mod_cast h0.1
  have h0_hiR : (sumConv (indicatorOne D) (indicatorOne E) v : ℝ) ≤ ((m0 + 1 : ℕ) : ℝ) * (cycConv q D0 E0 (v % q) : ℝ) := by
    exact_mod_cast h0.2
  have h1_loR : (m1 : ℝ) * (cycConv q D0 E0 ((v + Q) % q) : ℝ) ≤ (sumConv (indicatorOne D) (indicatorOne E) (v + Q) : ℝ) := by
    exact_mod_cast h1.1
  have h1_hiR : (sumConv (indicatorOne D) (indicatorOne E) (v + Q) : ℝ) ≤ ((m1 + 1 : ℕ) : ℝ) * (cycConv q D0 E0 ((v + Q) % q) : ℝ) := by
    exact_mod_cast h1.2
  have hq_loR : ((Q / q - 1 : ℕ) : ℝ) ≤ (m0 : ℝ) + (m1 : ℝ) := by
    exact_mod_cast hquot.1
  have hq_hiR : ((m0 + 1 : ℕ) : ℝ) + ((m1 + 1 : ℕ) : ℝ) ≤ ((Q / q + 2 : ℕ) : ℝ) := by
    have hnat : (m0 + 1) + (m1 + 1) ≤ Q / q + 2 := by omega
    exact_mod_cast hnat
  unfold cycConv
  rw [Nat.cast_add]
  constructor
  · calc
      ((Q / q - 1 : ℕ) : ℝ) * L0 ≤ ((m0 : ℝ) + (m1 : ℝ)) * L0 :=
        mul_le_mul_of_nonneg_right hq_loR hL0
      _ = (m0 : ℝ) * L0 + (m1 : ℝ) * L0 := by ring
      _ ≤ (m0 : ℝ) * (cycConv q D0 E0 (v % q) : ℝ) + (m1 : ℝ) * (cycConv q D0 E0 ((v + Q) % q) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hB0.1 (Nat.cast_nonneg m0))
          (mul_le_mul_of_nonneg_left hB1.1 (Nat.cast_nonneg m1))
      _ ≤ (sumConv (indicatorOne D) (indicatorOne E) v : ℝ) +
          (sumConv (indicatorOne D) (indicatorOne E) (v + Q) : ℝ) :=
        add_le_add h0_loR h1_loR
  · calc
      (sumConv (indicatorOne D) (indicatorOne E) v : ℝ) +
          (sumConv (indicatorOne D) (indicatorOne E) (v + Q) : ℝ)
        ≤ ((m0 + 1 : ℕ) : ℝ) * (cycConv q D0 E0 (v % q) : ℝ) +
          ((m1 + 1 : ℕ) : ℝ) * (cycConv q D0 E0 ((v + Q) % q) : ℝ) :=
        add_le_add h0_hiR h1_hiR
      _ ≤ ((m0 + 1 : ℕ) : ℝ) * U0 + ((m1 + 1 : ℕ) : ℝ) * U0 :=
        add_le_add (mul_le_mul_of_nonneg_left hB0.2 (Nat.cast_nonneg (m0 + 1)))
          (mul_le_mul_of_nonneg_left hB1.2 (Nat.cast_nonneg (m1 + 1)))
      _ = (((m0 + 1 : ℕ) : ℝ) + ((m1 + 1 : ℕ) : ℝ)) * U0 := by ring
      _ ≤ ((Q / q + 2 : ℕ) : ℝ) * U0 :=
        mul_le_mul_of_nonneg_right hq_hiR hU0_nonneg

end Erdos66
