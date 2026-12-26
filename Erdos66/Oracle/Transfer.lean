module

public import Erdos66.Fang.Factory
public import Erdos66.Oracle.Construction

/-! # From weighted tests to the finite input for the near and far estimates -/

@[expose] public section

namespace Erdos66.Oracle

open Finset Real
open Erdos66.Fang.Digit (Block Labeled repeated)
open scoped Classical

noncomputable section

noncomputable def tile {T Q : ℕ} {D : Set ℕ} (τ : ℕ → Fin T) (hQ : 0 < Q)
    (hD : ∀ x ∈ D, x < Q) (hT : T ≤ Q) : Erdos66.Fang.Digit.Tile Q where
  pos := hQ
  D := (Finset.range Q).filter fun x ↦ x ∈ D
  lt x hx := hD x (Finset.mem_filter.mp hx).2
  τ := fun x ↦ Fin.castLE hT (τ x)

private theorem mem_tile {T Q : ℕ} {D : Set ℕ} {τ : ℕ → Fin T} {hQ : 0 < Q}
    {hD : ∀ x ∈ D, x < Q} {hT : T ≤ Q} {x : ℕ} :
    x ∈ (tile τ hQ hD hT).D ↔ x ∈ D := by
  change x ∈ ((range Q).filter fun y ↦ y ∈ D) ↔ x ∈ D
  rw [mem_filter, mem_range]
  exact ⟨And.right, fun hx ↦ ⟨hD x hx, hx⟩⟩

private def carryFin (e : Bool) : Fin 2 := ⟨e.toNat, by cases e <;> decide⟩

/-- The extra labels have zero entries. -/
private def padRow {T Q : ℕ} (L : Row T) : Erdos66.Fang.Digit.Row (Fin Q) (Fin Q) :=
  fun e a b ↦ if h : a.val < T ∧ b.val < T then
    L ⟨a.val, h.1⟩ ⟨b.val, h.2⟩ (carryFin e) else 0

private theorem castLE_eq {T Q : ℕ} {hT : T ≤ Q} {a : Fin T} {b : Fin Q}
    (hb : b.val < T) : Fin.castLE hT a = b ↔ a = ⟨b.val, hb⟩ :=
  ⟨fun he ↦ Fin.ext (congrArg (@Fin.val Q) he), fun he ↦ Fin.ext (congrArg (@Fin.val T) he)⟩

section

variable {T Q : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
variable (hQ : 0 < Q) (hD : ∀ x ∈ D, x < Q) (hT : T ≤ Q)

private theorem mem_tile_pairs (v : ℕ) (e : Bool) (p : ℕ × ℕ) :
    p ∈ ((tile τ hQ hD hT).table (tile τ hQ hD hT)).pairs v false e ↔
      p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = v + (carryFin e).val * Q := by
  rw [Block.mem_pairs]
  change ((p.1 ∈ (tile τ hQ hD hT).D ∧ p.2 ∈ (tile τ hQ hD hT).D) ∧
    p.1 + p.2 + 0 = v + Q * e.toNat) ↔
    p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = v + e.toNat * Q
  simp only [mem_tile, Nat.add_zero, Nat.mul_comm Q e.toNat, and_assoc]

private theorem tile_entry (v : ℕ) :
    ((tile τ hQ hD hT).table (tile τ hQ hD hT)).entry v false =
      padRow (Q := Q) (table Q D τ v) := by
  funext e a b
  by_cases hab : a.val < T ∧ b.val < T
  · rw [padRow, dite_eq_left hab, Labeled.entry_eq, table, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, mem_tile_pairs (τ := τ) hQ hD hT,
      Prod.mk.injEq]
    change ((p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = v + (carryFin e).val * Q) ∧
      Fin.castLE hT (τ p.1) = a ∧ Fin.castLE hT (τ p.2) = b) ↔
      p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = v + (carryFin e).val * Q ∧
      τ p.1 = ⟨a.val, hab.1⟩ ∧ τ p.2 = ⟨b.val, hab.2⟩
    simp only [castLE_eq (hT := hT) (a := τ p.1) (b := a) hab.1,
      castLE_eq (hT := hT) (a := τ p.2) (b := b) hab.2, and_assoc]
  · rw [padRow, dite_eq_right hab]
    by_contra hn
    obtain ⟨p, _, ha, hb⟩ := Labeled.entry_pos.mp (Nat.pos_of_ne_zero hn)
    change Fin.castLE hT (τ p.1) = a at ha
    change Fin.castLE hT (τ p.2) = b at hb
    have ha' : a.val < T := by rw [← ha]; exact (τ p.1).isLt
    have hb' : b.val < T := by rw [← hb]; exact (τ p.2).isLt
    exact hab ⟨ha', hb'⟩

private theorem tile_pair_card (v : ℕ) (e : Bool) :
    (((tile τ hQ hD hT).table (tile τ hQ hD hT)).pairs v false e).card =
      sumConv (indicatorOne D) (indicatorOne D) (v + (carryFin e).val * Q) := by
  have hp : ((tile τ hQ hD hT).table (tile τ hQ hD hT)).pairs v false e =
      (Finset.HasAntidiagonal.antidiagonal (v + (carryFin e).val * Q)).filter
        (fun p : ℕ × ℕ ↦ p.1 ∈ D ∧ p.2 ∈ D) := by
    ext p
    rw [mem_tile_pairs (τ := τ) hQ hD hT, mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    tauto
  rw [hp, sumConv, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h₁ : p.1 ∈ D <;> by_cases h₂ : p.2 ∈ D <;> simp [indicatorOne, h₁, h₂]

private theorem tile_cyclic (v : ℕ) :
    ((tile τ hQ hD hT).table (tile τ hQ hD hT)).cyclic v false = cycConv Q D D v := by
  simp only [Block.cyclic, Fintype.sum_bool, tile_pair_card (τ := τ) hQ hD hT, cycConv,
    show (carryFin false).val = 0 from rfl, show (carryFin true).val = 1 from rfl,
    zero_mul, one_mul, add_zero, add_comm]

private theorem tile_rows_le :
    ((tile τ hQ hD hT).table (tile τ hQ hD hT)).rows.card ≤ (rows Q D τ).ncard := by
  let R : Finset (Row T) := (univ : Finset (Fin Q)).image (fun v ↦ table Q D τ v.val)
  have hR : (R : Set (Row T)) = rows Q D τ := by
    ext L
    simp only [R, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, rows,
      Set.mem_range]
  rw [← hR, Set.ncard_coe_finset]
  refine Finset.card_le_card_of_surjOn (padRow (T := T) (Q := Q)) ?_
  intro g hg
  simp only [Labeled.rows, Finset.mem_coe, Finset.mem_image] at hg
  obtain ⟨v, hv, rfl⟩ := hg
  let v' : Fin Q := ⟨v, Finset.mem_range.mp hv⟩
  exact ⟨table Q D τ v, Finset.mem_image.mpr ⟨v', Finset.mem_univ _, rfl⟩,
    (tile_entry (τ := τ) hQ hD hT v).symm⟩

end

private theorem sum_supported_labels {T Q : ℕ} (hT : T ≤ Q) (f : Fin Q → ℕ)
    (hzero : ∀ a, ¬ a.val < T → f a = 0) :
    (∑ a : Fin Q, f a) = ∑ a : Fin T, f (Fin.castLE hT a) := by
  let i : Fin T ↪ Fin Q := ⟨Fin.castLE hT, fun _ _ he ↦ Fin.ext (congrArg (@Fin.val Q) he)⟩
  let s := (univ : Finset (Fin T)).map i
  calc
    (∑ a : Fin Q, f a) = ∑ a ∈ s, f a := by
      symm
      refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) ?_
      intro a _ ha
      apply hzero a
      intro h
      exact ha (Finset.mem_map.mpr ⟨⟨a.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    _ = _ := by
      change (∑ a ∈ (univ : Finset (Fin T)).map i, f a) = ∑ a : Fin T, f (i a)
      rw [Finset.sum_map]

private theorem sum_repeated_padRow {T Q : ℕ} (hT : T ≤ Q) (L : Row T) (e : Bool) :
    (∑ a : Fin Q, ∑ b : Fin Q, repeated (padRow L e a b)) =
      ∑ a : Fin T, ∑ b : Fin T, repeated (L a b (carryFin e)) := by
  rw [sum_supported_labels hT (fun a ↦ ∑ b : Fin Q, repeated (padRow L e a b))
    (fun a ha ↦ by simp [padRow, ha, repeated])]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_supported_labels hT (fun b ↦ repeated (padRow L e (Fin.castLE hT a) b))
    (fun b hb ↦ by simp [padRow, hb, repeated])]
  refine sum_congr rfl fun b _ ↦ ?_
  have hab : (Fin.castLE hT a).val < T ∧ (Fin.castLE hT b).val < T :=
    ⟨a.isLt, b.isLt⟩
  rw [padRow, dite_eq_left hab]
  rfl

private theorem sum_carryFin (f : Fin 2 → ℕ) :
    (∑ e : Bool, f (carryFin e)) = ∑ e : Fin 2, f e := by
  simp only [Fintype.sum_bool, Fin.sum_univ_two, show carryFin false = 0 from rfl,
    show carryFin true = 1 from rfl, add_comm]

private theorem cell_le_deg {T : ℕ} (L : Row T) (a b : Fin T) (e : Fin 2) :
    L a b e ≤ deg L a := by
  unfold deg
  exact (single_le_sum (f := fun z : Fin 2 ↦ L a b z)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ e)).trans
    (single_le_sum (f := fun j : Fin T ↦ ∑ z, L a j z)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ b))

private theorem row_repeats_le_bad {T : ℕ} (L : Row T) :
    (∑ a, ∑ b, ∑ e, repeated (L a b e)) ≤ bad L := by
  unfold bad
  refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
  by_cases h : a ≠ b ∧ deg L a = 1 ∧ deg L b = 1
  · have hn : b ∉ {j | ¬ (a ≠ j ∧ deg L a = 1 ∧ deg L j = 1)} := fun hm ↦ hm h
    have he (e : Fin 2) : L a b e ≤ 1 := (cell_le_deg L a b e).trans_eq h.2.1
    rw [Set.indicator_of_notMem hn]
    simp [repeated, he]
  · have hm : b ∈ {j | ¬ (a ≠ j ∧ deg L a = 1 ∧ deg L j = 1)} := h
    rw [Set.indicator_of_mem hm]
    refine sum_le_sum fun e _ ↦ ?_
    unfold repeated
    split
    · exact Nat.zero_le _
    · exact le_rfl

private theorem tile_heavy_le {T Q : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hQ : 0 < Q) (hD : ∀ x ∈ D, x < Q) (hT : T ≤ Q) (v : ℕ) :
    ((tile τ hQ hD hT).table (tile τ hQ hD hT)).heavy v false ≤ bad (table Q D τ v) := by
  let L := table Q D τ v
  calc
    _ = ∑ e : Bool, ∑ a : Fin T, ∑ b : Fin T, repeated (L a b (carryFin e)) := by
      unfold Labeled.heavy Labeled.heavyRow
      refine sum_congr rfl fun e _ ↦ ?_
      rw [tile_entry (τ := τ) hQ hD hT v]
      exact sum_repeated_padRow hT L e
    _ = ∑ e : Fin 2, ∑ a : Fin T, ∑ b : Fin T, repeated (L a b e) :=
      sum_carryFin (fun e ↦ ∑ a : Fin T, ∑ b : Fin T, repeated (L a b e))
    _ = ∑ a : Fin T, ∑ b : Fin T, ∑ e : Fin 2, repeated (L a b e) := by
      calc
        _ = ∑ a : Fin T, ∑ e : Fin 2, ∑ b : Fin T, repeated (L a b e) := sum_comm
        _ = _ := sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ _ := row_repeats_le_bad L

theorem tile_good {T Q r : ℕ} {D : Set ℕ} {τ : ℕ → Fin T} {δ C : ℝ} {W : Fin r → ℕ → ℝ}
    (hQ : 0 < Q) (hT : T ≤ Q) (h : Refined δ C Q W D τ) :
    (tile τ hQ h.subset hT).Good δ C := by
  let A := tile τ hQ h.subset hT
  change A.Good δ C
  have hDcard : A.D.card = D.ncard := by
    have hset : (A.D : Set ℕ) = D := Set.ext fun _ ↦ mem_tile
    rw [← Set.ncard_coe_finset, hset]
  have hmean : (A.table A).mean = mean Q D := by
    change (A.D.card : ℝ) * (A.D.card : ℝ) / (Q : ℝ) = mean Q D
    rw [hDcard, mean, pow_two]
  have hhalf (x : ℕ) (hx : x ∈ A.D) (y : ℕ) (hy : y ∈ A.D) (he : A.τ x = A.τ y) :
      2*x < Q ↔ 2*y < Q :=
    h.halves x (A.lt x hx) y (A.lt y hy) (Fin.ext (congrArg (@Fin.val Q) he))
  refine {
    lo := by rw [hmean]; exact h.lo
    hi := by rw [hmean]; exact h.hi
    det := Labeled.deterministic_of_halves (A.table A) hhalf hhalf
    edge := ?_
    flat := ?_
    repeats := ?_
    records := ?_ }
  · intro v hv e a b
    rw [tile_entry (τ := τ) hQ h.subset hT v]
    by_cases hab : a.val < T ∧ b.val < T
    · rw [padRow, dite_eq_left hab]
      have hcap : cap ≤ 2 ^ 96 := by norm_num [cap]
      exact ((cell_le_deg _ _ _ _).trans (h.mult v hv _)).trans hcap
    · simp [padRow, hab]
  · intro v hv
    have hc : (A.table A).cyclic v false = cycConv Q D D v :=
      tile_cyclic (τ := τ) hQ h.subset hT v
    rw [hc, hmean]
    exact h.flat v hv
  · intro v hv
    rw [hmean]
    exact (Nat.cast_le.mpr (tile_heavy_le (τ := τ) hQ h.subset hT v)).trans (h.clean v hv)
  · have hp : 0 < (A.table A).rows.card := by
      refine Finset.card_pos.mpr ⟨(A.table A).entry 0 false, ?_⟩
      simp only [Labeled.rows, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hQ, rfl⟩
    have hb : ((A.table A).rows.card : ℝ) ≤ (Q : ℝ) ^ δ :=
      (Nat.cast_le.mpr (tile_rows_le (τ := τ) hQ h.subset hT)).trans h.lists
    exact (log_le_log (Nat.cast_pos.mpr hp) hb).trans_eq (log_rpow (Nat.cast_pos.mpr hQ) δ)

end
end Erdos66.Oracle

/-!
## From the 48-digit oracle to the near/far experiments

The refined labels retain the half of the digit. Together with the target,
this fixes the outgoing carry even when the incoming carry is one.

`Erdos66/Fang` adapts the near/far argument of Chengyi Fang's MathLab release
[erdos-66-limit-v1.0.0](https://github.com/F1Justin/MathLab/releases/tag/erdos-66-limit-v1.0.0)
(original paths in the source headers, MIT license in that directory). The block
construction here replaces the release's finite digit construction. Its endpoint
multiplicity bound costs up to 96 rather than 16 bits per digit. This increases
the product bound in `Fang/DigitsConstants.lean` and requires higher precision in
`Fang/Quality.lean`; the truncation order remains `2^20 * d`.
-/

namespace Erdos66.Oracle
open Finset Filter Real Fang.Remote
open scoped Classical

/-- A fixed power saving in the hashed weight pays for the smaller subpower hash
used in the far-pair argument, uniformly even for a test of zero mass. -/
private theorem absorb {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      C * (1 + (log q)^3 * t / (q : ℝ)^(1/2 + ε)) ≤
        20 * (log (log q))^2 + 20 * (t / √(q : ℝ) / hashSize q) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    loglog_nat_atTop.eventually_ge_atTop C, eventually_hash_sqrt C,
    eventually_hash_cost (half_pos hε)] with q hq hlog hs hh
  intro t ht
  have hq' := zero_lt_one.trans_le hq
  have hH : (1 : ℝ) ≤ hashSize q := by exact_mod_cast hashSize_pos q
  have hH' := zero_lt_one.trans_le hH
  have h0 : 0 ≤ log q := log_nonneg hq
  have h1 : C ≤ (log (log q))^2 := hlog.trans (le_self_pow₀ (hC.trans hlog) (by decide))
  have h2 : C * (log q)^3 ≤ (hashSize q : ℝ) := by
    have hsqrt : √(hashSize q : ℝ) ≤ (hashSize q : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hH'.le, le_self_pow₀ hH (by decide)⟩
    refine le_trans ?_ (hs.trans hsqrt)
    exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hC) (by positivity))
      (by simp)
  have h3 : (hashSize q : ℝ)^2 ≤ (q : ℝ)^ε := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hq']
    push_cast
    linarith only [hh]
  have h4 : C * (log q)^3 * (hashSize q : ℝ) ≤ (q : ℝ)^ε := by
    rw [sq] at h3
    exact (mul_le_mul_of_nonneg_right h2 hH'.le).trans h3
  have ht' : C * ((log q)^3 * t / (q : ℝ)^(1/2 + ε)) ≤ t / √(q : ℝ) / hashSize q := by
    rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = t * (√(q : ℝ) * (C * (log q)^3 * (hashSize q : ℝ))) := by ring
      _ ≤ t * (√(q : ℝ) * (q : ℝ)^ε) := by gcongr
      _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_add hq']
  linarith only [h1, ht', sq_nonneg (log (log q)),
    show 0 ≤ t / √(q : ℝ) / hashSize q by positivity]

private noncomputable def test (P : Finset ℕ) (y : ℕ) : ℝ := if y ∈ P then 1 else 0

private theorem test_sum {q : ℕ} {P : Finset ℕ} (hP : P ⊆ range q) :
    ∑ y ∈ range q, test P y = (P.card : ℝ) := by
  have he : (range q).filter (· ∈ P) = P := by
    ext y
    exact mem_filter.trans ⟨And.right, fun hy ↦ ⟨hP hy, hy⟩⟩
  simp only [test, sum_boole, he]

/-- In a residue class the second summand determines the first one. -/
private theorem test_bound {q : ℕ} {P A : Finset ℕ} {D : Set ℕ} {b : ℝ}
    (hP : P ⊆ range q) (hA : ∀ x, x ∈ A ↔ x ∈ D) (hD : ∀ x ∈ D, x < q)
    (hb : ∀ v < q, old q D (test P) v ≤ b) : CyclicBound q P A b := by
  intro v hv
  have he : A = (range q).filter (· ∈ D) := by
    ext x
    rw [hA, mem_filter, mem_range]
    exact ⟨fun hx ↦ ⟨hD x hx, hx⟩, And.right⟩
  refine le_trans (le_of_eq ?_) (hb v hv)
  rw [cyclic_card_hit (fun _ hy ↦ mem_range.mp (hP hy)), he, filter_filter, ← sum_boole]
  refine sum_congr rfl fun x hx ↦ ?_
  have hxq := mem_range.mp hx
  have hm : ((v + q - x) % q + x) % q = v := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  have hi : hit q P v x ↔ (v + q - x) % q ∈ P := by
    constructor
    · rintro ⟨y, hy, h⟩
      have hr : y + x ≡ (v + q - x) % q + x [MOD q] := h.trans hm.symm
      rwa [← (Nat.ModEq.add_right_cancel' x hr).eq_of_lt_of_lt (mem_range.mp (hP hy))
        (Nat.mod_lt _ (by omega))]
    · exact fun h ↦ ⟨_, h, hm⟩
  by_cases h : x ∈ D <;> simp [h, hi, test]

/-- Specialize to the indicator functions of the supplied sets. The constants
and the threshold are chosen before the family of tests is known. -/
theorem to_finite_input (h : StrongOracle) : Fang.Digit.FiniteInput := by
  intro δ hδ hδ'
  obtain ⟨q₀, C, hq₀, hC, ho⟩ := h δ hδ hδ'
  have hε : 0 < δ / (8*C) := div_pos hδ (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop q₀, absorb hC hε] with q hq habs
  intro S hs hp
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let W := fun j ↦ test (e j).val
  have hw : Weights q W := by
    intro j y _
    unfold W test
    split <;> norm_num
  obtain ⟨D, T, τ, hd⟩ := ho q hq S.card hs W hw
  have hpos : 0 < q := by omega
  have hT : T ≤ q := by
    have hb : (T : ℝ) ≤ (q : ℝ)^(1 : ℝ) := hd.alphabet.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos : (1 : ℝ) ≤ q)
        (by linarith : δ ≤ 1))
    simpa using hb
  let A := tile τ hpos hd.subset hT
  have ha (x : ℕ) : x ∈ A.D ↔ x ∈ D := by
    change x ∈ (range q).filter (· ∈ D) ↔ _
    rw [mem_filter, mem_range]
    exact ⟨And.right, fun hx ↦ ⟨hd.subset x hx, hx⟩⟩
  refine ⟨A, tile_good hpos hT hd, ?_, ?_⟩
  · intro P hP
    let j := e.symm ⟨P, hP⟩
    have he : W j = test P := by simp [W, j]
    refine test_bound (hp P hP) ha hd.subset fun v hv ↦ ?_
    simpa only [he, test_sum (hp P hP)] using hd.tests j v hv
  · intro P hP u
    let j := e.symm ⟨P, hP⟩
    have he : W j = test P := by simp [W, j]
    let a : Fin T := ⟨u.val % T, Nat.mod_lt _ hd.pos⟩
    have hcap : CyclicBound q P (A.D.filter fun x ↦ τ x = a)
        (20 * (log (log q))^2 + 20 * ((P.card : ℝ) / √(q : ℝ) / hashSize q)) := by
      apply test_bound (D := {x | x ∈ D ∧ τ x = a}) (hp P hP)
      · intro x
        simp only [mem_filter, ha, Set.mem_ofPred_eq]
      · exact fun x hx ↦ hd.subset x hx.1
      · intro v hv
        refine le_trans ?_ (habs (P.card : ℝ) (Nat.cast_nonneg _))
        simpa only [he, test_sum (hp P hP)] using hd.hashed j v hv a
    refine hcap.subsets (Subset.refl _) (fun x hx ↦ ?_)
    obtain ⟨hx', heq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx', Fin.ext ?_⟩
    change (τ x).val = u.val % T
    rw [← heq]
    exact (Nat.mod_eq_of_lt (τ x).isLt).symm

theorem finite_digit : Fang.Digit.FiniteInput := to_finite_input strong

end Erdos66.Oracle
