module

public import Erdos66.Digits.Cyclic

/-! # Carry records, collisions and their error bounds -/

@[expose] public section

/-! ## Collision budgets for finite label tables -/

namespace Erdos66.LabelTable

open scoped BigOperators

section Finite

variable {α κ : Type*} [Fintype κ]

/-- The combined mass of a label cell, summing over carries. -/
def w (L : α → α → κ → ℕ) (a b : α) : ℕ := ∑ e : κ, L a b e

variable [Fintype α]

/-- The mass incident to a given first label, including its diagonal cell. -/
def degree (L : α → α → κ → ℕ) (a : α) : ℕ := ∑ b : α, w L a b

/-- The total mass of cells whose endpoint labels agree. -/
def diagonal (L : α → α → κ → ℕ) : ℕ := ∑ a : α, w L a a

variable [DecidableEq α]

def badOneAt (L : α → α → κ → ℕ) (a b : α) : ℕ :=
  if a ≠ b ∧ degree L a = 1 then 0 else w L a b

def badTwoAt (L : α → α → κ → ℕ) (a b : α) : ℕ :=
  if a ≠ b ∧ degree L a = 1 ∧ degree L b = 1 then 0 else w L a b

/-- Mass rejected by the distinct-label test or the first endpoint's degree test. -/
def badOne (L : α → α → κ → ℕ) : ℕ := ∑ a : α, ∑ b : α, badOneAt L a b

/-- Mass rejected by the distinct-label test or either endpoint's degree test. -/
def badTwo (L : α → α → κ → ℕ) : ℕ := ∑ a : α, ∑ b : α, badTwoAt L a b

theorem badOne_le_badTwo (L : α → α → κ → ℕ) : badOne L ≤ badTwo L := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases h : a ≠ b ∧ degree L a = 1
  · simp [badOneAt, h]
  · have h' : ¬ (a ≠ b ∧ degree L a = 1 ∧ degree L b = 1) := fun hh => h ⟨hh.1, hh.2.1⟩
    simp [badOneAt, badTwoAt, h, h']

/-- Rejection at either endpoint is covered by the two oriented one-sided tests.
Those tests both count every diagonal cell, so one copy can be saved. -/
theorem badTwo_add_diagonal_le_two_mul_badOne (L : α → α → κ → ℕ)
    (hsym : ∀ a b, w L a b = w L b a) :
    badTwo L + diagonal L ≤ 2 * badOne L := by
  have hdiag : (∑ a : α, ∑ b : α, if b = a then w L a b else 0) = diagonal L := by
    simp [diagonal, Finset.sum_ite_eq']
  have hflip : (∑ a : α, ∑ b : α, badOneAt L b a) = badOne L := by
    unfold badOne
    exact Finset.sum_comm
  calc
    badTwo L + diagonal L =
        ∑ a : α, ∑ b : α, (badTwoAt L a b + (if b = a then w L a b else 0)) := by
      rw [← hdiag]
      simp only [badTwo, Finset.sum_add_distrib]
    _ ≤ ∑ a : α, ∑ b : α, (badOneAt L a b + badOneAt L b a) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hab : a = b
      · subst b
        simp [badOneAt, badTwoAt]
      · have hba : b ≠ a := Ne.symm hab
        simp [badOneAt, badTwoAt, hab, hba, ← hsym a b]
        by_cases ha : degree L a = 1 <;> by_cases hb : degree L b = 1 <;>
          simp [ha, hb]
    _ = 2 * badOne L := by
      simp only [Finset.sum_add_distrib, hflip, two_mul, badOne]

end Finite

section Cyclic

variable {α : Type*} [DecidableEq α]

def cyclicPairs (Q : ℕ) (D : Finset ℕ) (τ : ℕ → α) (v : ℕ)
    (a b : α) (e : Fin 2) : Finset (ℕ × ℕ) :=
  (D ×ˢ D).filter fun p => p.1 + p.2 = v + e.val * Q ∧ τ p.1 = a ∧ τ p.2 = b

/-- Ordered pairs with the specified labels, residue and carry. -/
def cyclic (Q : ℕ) (D : Finset ℕ) (τ : ℕ → α) (v : ℕ)
    (a b : α) (e : Fin 2) : ℕ := (cyclicPairs Q D τ v a b e).card

theorem cyclic_eq_ncard (Q : ℕ) (D : Finset ℕ) (τ : ℕ → α) (v : ℕ) (a b : α) (e : Fin 2) :
    cyclic Q D τ v a b e =
      {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = v + e.val * Q ∧
        τ p.1 = a ∧ τ p.2 = b}.ncard := by
  rw [cyclic, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext p
  simp only [cyclicPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Set.mem_ofPred_eq, and_assoc]

private theorem cyclicPairs_mem_swap {Q v : ℕ} {D : Finset ℕ} {τ : ℕ → α}
    {a b : α} {e : Fin 2} {p : ℕ × ℕ} (hp : p ∈ cyclicPairs Q D τ v a b e) :
    p.swap ∈ cyclicPairs Q D τ v b a e := by
  unfold cyclicPairs at hp ⊢
  obtain ⟨hp, hsum, ha, hb⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hy, hx⟩, (Nat.add_comm p.2 p.1).trans hsum, hb, ha⟩

theorem cyclic_symm (Q : ℕ) (D : Finset ℕ) (τ : ℕ → α) (v : ℕ)
    (a b : α) (e : Fin 2) : cyclic Q D τ v a b e = cyclic Q D τ v b a e := by
  unfold cyclic
  exact Finset.card_bij' (fun p _ => Prod.swap p) (fun p _ => Prod.swap p)
    (fun _ hp => cyclicPairs_mem_swap hp) (fun _ hp => cyclicPairs_mem_swap hp)
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p)

theorem w_cyclic_symm (Q : ℕ) (D : Finset ℕ) (τ : ℕ → α) (v : ℕ) (a b : α) :
    w (cyclic Q D τ v) a b = w (cyclic Q D τ v) b a := by
  unfold w
  exact Finset.sum_congr rfl (fun e _ => cyclic_symm Q D τ v a b e)

end Cyclic

end Erdos66.LabelTable

/-! ## Weighted digit data

The unrefined labels retain the half of the digit. Keeping this invariant through
hashing makes the output carry deterministic, including for nonzero input carry.
The multiplicity bound here controls a whole row, not just one cell.
-/

namespace Erdos66.Oracle
open Finset Real
noncomputable section

abbrev cap : ℕ := 2 ^ 49 * 6 ^ 16

def mean (Q : ℕ) (D : Set ℕ) : ℝ := (D.ncard : ℝ) ^ 2 / Q

def table {T : ℕ} (Q : ℕ) (D : Set ℕ) (τ : ℕ → Fin T) (v : ℕ)
    (a b : Fin T) (e : Fin 2) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 + p.2 = v + e.val * Q ∧
    τ p.1 = a ∧ τ p.2 = b}.ncard

abbrev Row (T : ℕ) := Fin T → Fin T → Fin 2 → ℕ

def deg {T : ℕ} (L : Row T) (a : Fin T) : ℕ := ∑ b, ∑ e, L a b e

def bad {T : ℕ} (L : Row T) : ℕ :=
  ∑ a, ∑ b, Set.indicator {b | ¬ (a ≠ b ∧ deg L a = 1 ∧ deg L b = 1)}
    (fun b ↦ ∑ e, L a b e) b

def rows {T : ℕ} (Q : ℕ) (D : Set ℕ) (τ : ℕ → Fin T) : Set (Row T) :=
  Set.range fun v : Fin Q ↦ table Q D τ v.val

def old (Q : ℕ) (D : Set ℕ) (W : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ x ∈ range Q, Set.indicator D (fun z ↦ W ((v + Q - z) % Q)) x

def Weights {r : ℕ} (Q : ℕ) (W : Fin r → ℕ → ℝ) : Prop :=
  ∀ j y, y < Q → 0 ≤ W j y ∧ W j y ≤ 1

/-- `s` is the exponent budget for both the alphabet and the set of entire rows. -/
structure Data {r T : ℕ} (δ C s : ℝ) (Q : ℕ) (W : Fin r → ℕ → ℝ)
    (D : Set ℕ) (τ : ℕ → Fin T) : Prop where
  subset : ∀ x ∈ D, x < Q
  pos : 1 ≤ T
  lo : 1 ≤ mean Q D
  hi : mean Q D ≤ C
  flat : ∀ v < Q, |(cycConv Q D D v : ℝ) - mean Q D| ≤ δ * mean Q D
  alphabet : (T : ℝ) ≤ (Q : ℝ) ^ s
  lists : ((rows Q D τ).ncard : ℝ) ≤ (Q : ℝ) ^ s
  mult : ∀ v < Q, ∀ a, deg (table Q D τ v) a ≤ cap
  clean : ∀ v < Q, (bad (table Q D τ v) : ℝ) ≤ δ * mean Q D
  tests : ∀ j v, v < Q → old Q D (W j) v ≤
    C * (log Q) ^ 3 * (1 + (∑ y ∈ range Q, W j y) / √(Q : ℝ))
  halves : ∀ x < Q, ∀ y < Q, τ x = τ y → (2*x < Q ↔ 2*y < Q)

structure Refined {r T : ℕ} (δ C : ℝ) (Q : ℕ) (W : Fin r → ℕ → ℝ)
    (D : Set ℕ) (τ : ℕ → Fin T) : Prop extends Data δ C δ Q W D τ where
  hashed : ∀ j v, v < Q → ∀ a, old Q {x | x ∈ D ∧ τ x = a} (W j) v ≤
    C * (1 + (log Q) ^ 3 * (∑ y ∈ range Q, W j y) / (Q : ℝ) ^ (1/2 + δ / (8*C)))

def BaseOracle : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ Q₀ : ℕ, ∃ C : ℝ, 2 ≤ Q₀ ∧ 1 ≤ C ∧
    ∀ Q ≥ Q₀, ∀ r : ℕ, (r : ℝ) ≤ (log Q) ^ 5 →
      ∀ W : Fin r → ℕ → ℝ, Weights Q W →
        ∃ (D : Set ℕ) (T : ℕ) (τ : ℕ → Fin T), Data δ C (δ/2) Q W D τ

def StrongOracle : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ Q₀ : ℕ, ∃ C : ℝ, 2 ≤ Q₀ ∧ 1 ≤ C ∧
    ∀ Q ≥ Q₀, ∀ r : ℕ, (r : ℝ) ≤ (log Q) ^ 5 →
      ∀ W : Fin r → ℕ → ℝ, Weights Q W →
        ∃ (D : Set ℕ) (T : ℕ) (τ : ℕ → Fin T), Refined δ C Q W D τ

end
end Erdos66.Oracle

/-! ## Events charged to the first endpoint of an ordered pair -/

namespace Erdos66.Oracle
noncomputable section

abbrev Point := (ℕ × ℕ) × Fin 2

def PairAt (Q : ℕ) (D : Set ℕ) (v : ℕ) (p : Point) : Prop :=
  p.1.1 ∈ D ∧ p.1.2 ∈ D ∧ p.1.1 + p.1.2 = v + p.2.val * Q

def Collision {T : ℕ} (Q : ℕ) (D : Set ℕ) (τ : ℕ → Fin T) (v : ℕ) (p : Point) : Prop :=
  τ p.1.1 = τ p.1.2 ∨ ∃ x' y' : ℕ, ∃ e' : Fin 2,
    x' ∈ D ∧ y' ∈ D ∧ x' + y' = v + e'.val * Q ∧
    (x' ≠ p.1.1 ∨ y' ≠ p.1.2) ∧ τ x' = τ p.1.1

def rejected {T : ℕ} (Q : ℕ) (D : Set ℕ) (τ : ℕ → Fin T) (v : ℕ) : Set Point :=
  {p | PairAt Q D v p ∧ Collision Q D τ v p}

/-- The weighted cyclic count in the block construction, restricted to an event. -/
def marked (Q : ℕ) (D : Set ℕ) (v : ℕ) (S : Set (ℕ × ℕ)) : ℕ :=
  cycPairConv Q (fun p ↦ indicatorOne D p.1 * indicatorOne D p.2 *
    Set.indicator S (Function.const (ℕ × ℕ) 1) p) v

end
end Erdos66.Oracle

section
set_option autoImplicit false

namespace Erdos66.Oracle
open Finset Real

/-- The two carry slices each satisfy the hash bound, and together determine the refined row. -/
theorem refined_lists {Q T H : ℕ} {D : Set ℕ} {τ : ℕ → Fin T} {δ : ℝ}
    (hD : ∀ x ∈ D, x < Q) (h : ℕ → Fin H)
    (hrows : ((rows Q D τ).ncard : ℝ) ≤ (Q : ℝ) ^ ((δ/2)/2))
    (href : ∀ P : ℕ → Set (ℕ × ℕ),
      (∀ v < Q, ∀ xy ∈ P v, xy.1 ∈ D ∧ xy.2 ∈ D ∧ (xy.1 + xy.2) % Q = v ∧ (xy.2,xy.1) ∈ P v) →
      ({L : Set (Fin T × Fin T) | ∃ v < Q, ∀ a, a ∈ L ↔
        ∃ xy ∈ P v, τ xy.1 = a.1 ∧ τ xy.2 = a.2}.ncard : ℝ) ≤ (Q : ℝ) ^ ((δ/2)/2) →
      ({M : (Fin T × Fin H) → (Fin T × Fin H) → ℕ | ∃ v < Q, ∀ a b, M a b =
        {xy : ℕ × ℕ | xy ∈ P v ∧ (τ xy.1, h xy.1) = a ∧ (τ xy.2,h xy.2) = b}.ncard}.ncard : ℝ)
          ≤ (Q : ℝ) ^ (δ/2)) :
    ((rows Q D (fun x ↦ finProdFinEquiv (τ x, h x))).ncard : ℝ) ≤ (Q : ℝ) ^ δ := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    have hempty : rows 0 D (fun x ↦ finProdFinEquiv (τ x, h x)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro L ⟨v, _⟩
      exact Fin.elim0 v
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _
  have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)

  let P (e : Fin 2) (v : ℕ) : Set (ℕ × ℕ) :=
    {xy | xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 + xy.2 = v + e.val * Q}
  have hP (e : Fin 2) : ∀ v < Q, ∀ xy ∈ P e v,
      xy.1 ∈ D ∧ xy.2 ∈ D ∧ (xy.1 + xy.2) % Q = v ∧ (xy.2, xy.1) ∈ P e v := by
    rintro v hv xy ⟨hx, hy, hsum⟩
    refine ⟨hx, hy, ?_, ⟨hy, hx, ?_⟩⟩
    · rw [hsum, Nat.mul_comm e.val Q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    · exact (Nat.add_comm _ _).trans hsum
  have hPFinite (e : Fin 2) (v : ℕ) : (P e v).Finite :=
    ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)).subset
      (fun xy hxy ↦ ⟨hD xy.1 hxy.1, hD xy.2 hxy.2.1⟩)
  have htable {U : ℕ} (σ : ℕ → Fin U) (v : ℕ) (a b : Fin U) (e : Fin 2) :
      table Q D σ v a b e =
        {xy : ℕ × ℕ | xy ∈ P e v ∧ σ xy.1 = a ∧ σ xy.2 = b}.ncard := by
    unfold table
    apply congrArg Set.ncard
    refine Set.ext fun xy ↦ ?_
    constructor
    · rintro ⟨hx, hy, hs, ha, hb⟩
      exact ⟨⟨hx, hy, hs⟩, ha, hb⟩
    · rintro ⟨⟨hx, hy, hs⟩, ha, hb⟩
      exact ⟨hx, hy, hs, ha, hb⟩

  let support (e : Fin 2) (L : Row T) : Set (Fin T × Fin T) := {a | 0 < L a.1 a.2 e}
  let supports (e : Fin 2) : Set (Set (Fin T × Fin T)) :=
    {L | ∃ v < Q, ∀ a, a ∈ L ↔ ∃ xy ∈ P e v, τ xy.1 = a.1 ∧ τ xy.2 = a.2}
  have hsupport (e : Fin 2) (v : ℕ) (a : Fin T × Fin T) :
      a ∈ support e (table Q D τ v) ↔ ∃ xy ∈ P e v, τ xy.1 = a.1 ∧ τ xy.2 = a.2 := by
    have hfin : {xy : ℕ × ℕ | xy ∈ P e v ∧ τ xy.1 = a.1 ∧ τ xy.2 = a.2}.Finite :=
      (hPFinite e v).subset (fun _ hx ↦ hx.1)
    change 0 < table Q D τ v a.1 a.2 e ↔ _
    rw [htable]
    exact Set.ncard_pos hfin
  have hSupports (e : Fin 2) : ((supports e).ncard : ℝ) ≤ (Q : ℝ) ^ ((δ/2)/2) := by
    have himage : supports e = support e '' rows Q D τ := by
      refine Set.ext fun L ↦ ?_
      constructor
      · rintro ⟨v, hv, hL⟩
        refine ⟨table Q D τ v, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
        exact Set.ext fun a ↦ (hsupport e v a).trans (hL a).symm
      · rintro ⟨L₀, ⟨v, rfl⟩, rfl⟩
        exact ⟨v.val, v.isLt, hsupport e v.val⟩
    have hfin : (rows Q D τ).Finite := Set.finite_range _
    have hle : (support e '' rows Q D τ).ncard ≤ (rows Q D τ).ncard :=
      Set.ncard_image_le hfin
    rw [himage]
    exact (Nat.cast_le.mpr hle).trans hrows

  let Mat := (Fin T × Fin H) → (Fin T × Fin H) → ℕ
  let M (e : Fin 2) (v : ℕ) : Mat := fun a b ↦
    {xy : ℕ × ℕ | xy ∈ P e v ∧ (τ xy.1, h xy.1) = a ∧ (τ xy.2, h xy.2) = b}.ncard
  let mats (e : Fin 2) : Set Mat := {L | ∃ v < Q, ∀ a b, L a b = M e v a b}
  have hMats (e : Fin 2) : ((mats e).ncard : ℝ) ≤ (Q : ℝ) ^ (δ/2) :=
    href (P e) (hP e) (hSupports e)
  have hMatsFinite (e : Fin 2) : (mats e).Finite := by
    have hrange : mats e = Set.range (fun v : Fin Q ↦ M e v.val) := by
      refine Set.ext fun L ↦ ?_
      constructor
      · rintro ⟨v, hv, hL⟩
        exact ⟨⟨v, hv⟩, funext fun a ↦ funext fun b ↦ (hL a b).symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨v.val, v.isLt, fun _ _ ↦ rfl⟩
    rw [hrange]
    exact Set.finite_range _

  let E : Fin T × Fin H ≃ Fin (T * H) := finProdFinEquiv
  let σ : ℕ → Fin (T * H) := fun x ↦ E (τ x, h x)
  have hMTable (e : Fin 2) (v : ℕ) (a b : Fin T × Fin H) :
      table Q D σ v (E a) (E b) e = M e v a b := by
    rw [htable]
    simp only [M, σ, E.apply_eq_iff_eq]
  let split (L : Row (T * H)) : Mat × Mat :=
    (fun a b ↦ L (E a) (E b) 0, fun a b ↦ L (E a) (E b) 1)
  have hMaps : Set.MapsTo split (rows Q D σ) (mats 0 ×ˢ mats 1) := by
    rintro L ⟨v, rfl⟩
    exact ⟨⟨v.val, v.isLt, hMTable 0 v.val⟩, ⟨v.val, v.isLt, hMTable 1 v.val⟩⟩
  have hInj : Function.Injective split := by
    intro L L' hL
    funext a b e
    obtain ⟨a', rfl⟩ := E.surjective a
    obtain ⟨b', rfl⟩ := E.surjective b
    fin_cases e
    · exact congrFun (congrFun (congrArg Prod.fst hL) a') b'
    · exact congrFun (congrFun (congrArg Prod.snd hL) a') b'

  have h0 := hMatsFinite 0
  have h1 := hMatsFinite 1
  have hprod := h0.prod h1
  have hprodCard : (mats 0 ×ˢ mats 1).ncard = (mats 0).ncard * (mats 1).ncard := by
    have hfinset : hprod.toFinset = h0.toFinset ×ˢ h1.toFinset := by
      ext ab
      simp only [Set.Finite.mem_toFinset, Finset.mem_product, Set.mem_prod]
    rw [Set.ncard_eq_toFinset_card _ hprod, hfinset, Finset.card_product,
      ← Set.ncard_eq_toFinset_card _ h0, ← Set.ncard_eq_toFinset_card _ h1]
  have hCard : (rows Q D σ).ncard ≤ (mats 0).ncard * (mats 1).ncard := by
    rw [← hprodCard]
    exact Set.ncard_le_ncard_of_injOn split hMaps hInj.injOn hprod
  change ((rows Q D σ).ncard : ℝ) ≤ (Q : ℝ) ^ δ
  calc
    _ ≤ ((mats 0).ncard : ℝ) * ((mats 1).ncard : ℝ) := by exact_mod_cast hCard
    _ ≤ (Q : ℝ) ^ (δ/2) * (Q : ℝ) ^ (δ/2) :=
      mul_le_mul (hMats 0) (hMats 1) (Nat.cast_nonneg _) (Real.rpow_nonneg hQr.le _)
    _ = _ := by rw [← Real.rpow_add hQr, show δ / 2 + δ / 2 = δ by ring]

end Erdos66.Oracle

end

namespace Erdos66.Oracle
open Finset Real

/-- Tune the lift so that the endpoint spread and the three rejection costs fit the tolerance. -/
theorem tuning {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ f K₀ : ℕ, 2 ≤ f ∧ 4 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → ∀ A B μ : ℝ, 0 < A → 0 ≤ B →
      B ≤ (1 + (δ/4)/20) * A →
      ((K-1 : ℕ) : ℝ) * ((f-1 : ℕ) : ℝ)^48 * A ≤ μ →
      μ ≤ ((K+2 : ℕ) : ℝ) * ((f+1 : ℕ) : ℝ)^48 * B →
      (∀ w : ℝ, ((K-1 : ℕ) : ℝ) * ((f-1 : ℕ) : ℝ)^48 * A ≤ w →
         w ≤ ((K+2 : ℕ) : ℝ) * ((f+1 : ℕ) : ℝ)^48 * B → |w - μ| ≤ δ * μ) ∧
      2 * (2 * ((f+1 : ℕ) : ℝ)^48 * B + (K : ℝ) * 96 * ((f+1 : ℕ) : ℝ)^47 * B +
        ((δ/4)/4) * (((K+2 : ℕ) : ℝ) * ((f+1 : ℕ) : ℝ)^48 * B)) ≤ δ * μ := by
  let ε : ℝ := (δ / 4) / 4
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hfac : 0 ≤ 1 - ε := by dsimp only [ε]; linarith only [hδ']
  obtain ⟨f, hf⟩ := exists_nat_gt (max 2 (96 / ε))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 4 (3 / ε))
  obtain ⟨hfmin, hfLarge⟩ := max_lt_iff.mp hf
  obtain ⟨hK₀min, hKLarge⟩ := max_lt_iff.mp hK₀
  have hf₂ : 2 ≤ f := by exact_mod_cast hfmin.le
  have hK₀₄ : 4 ≤ K₀ := by exact_mod_cast hK₀min.le
  refine ⟨f, K₀, hf₂, hK₀₄, ?_⟩
  intro K hK A B μ hA hB hAB hL hU
  let k₁ : ℝ := ((K - 1 : ℕ) : ℝ)
  let k₂ : ℝ := ((K + 2 : ℕ) : ℝ)
  let x : ℝ := ((f - 1 : ℕ) : ℝ)
  let y : ℝ := ((f + 1 : ℕ) : ℝ)
  let L : ℝ := k₁ * x ^ 48 * A
  let U : ℝ := k₂ * y ^ 48 * B
  change L ≤ μ at hL
  change μ ≤ U at hU
  have hk₁ : 0 ≤ k₁ := Nat.cast_nonneg _
  have hk₂ : 0 ≤ k₂ := Nat.cast_nonneg _
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 < y := Nat.cast_pos.mpr (by omega : 0 < f + 1)
  have hfy : (f : ℝ) ≤ y := Nat.cast_le.mpr (Nat.le_succ f)
  have hKk : (K : ℝ) ≤ k₂ := Nat.cast_le.mpr (by omega : K ≤ K + 2)
  have hf96 : 96 ≤ ε * y :=
    ((div_lt_iff₀' hε).mp hfLarge).le.trans (mul_le_mul_of_nonneg_left hfy hε.le)
  have hK₀K : (K₀ : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hk₃ : 3 ≤ ε * k₂ :=
    ((div_lt_iff₀' hε).mp hKLarge).le.trans
      (mul_le_mul_of_nonneg_left (hK₀K.trans hKk) hε.le)
  have hkDiff : k₂ = k₁ + 3 := by
    simp only [k₁, k₂, Nat.cast_add, Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have hkClose : (1 - ε) * k₂ ≤ k₁ := by
    calc
      (1 - ε) * k₂ = k₂ - ε * k₂ := by rw [sub_mul, one_mul]
      _ ≤ k₂ - 3 := sub_le_sub_left hk₃ _
      _ = k₁ := by rw [hkDiff]; ring
  have hxClose : (1 - ε) * y ^ 48 ≤ x ^ 48 := by
    have hxy : x = y - 2 := by
      simp only [x, y, Nat.cast_add, Nat.cast_sub (show 1 ≤ f by omega), Nat.cast_one]
      ring
    let t : ℝ := 2 / y
    have hrel : (48 : ℝ) * t ≤ ε := by
      dsimp only [t]
      rw [← mul_div_assoc, div_le_iff₀ hy]
      simpa only [show (48 : ℝ) * 2 = 96 by norm_num] using hf96
    have hbern : 1 - 48 * t ≤ (1 - t) ^ 48 := by
      simpa only [Nat.cast_ofNat, sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith only [hrel, hfac]) 48
    have hratio : x / y = 1 - t := by
      dsimp only [t]
      rw [hxy, sub_div, div_self hy.ne']
    have hpow : 1 - ε ≤ (x / y) ^ 48 := by
      rw [hratio]
      exact (sub_le_sub_left hrel 1).trans hbern
    rw [div_pow] at hpow
    exact (le_div_iff₀ (pow_pos hy 48)).mp hpow
  have hBClose : (1 - ε) * B ≤ A := by
    have hratio : (1 - ε) * (1 + (δ / 4) / 20) ≤ 1 := by
      dsimp only [ε]
      nlinarith only [hδ, sq_nonneg δ]
    calc
      (1 - ε) * B ≤ (1 - ε) * ((1 + (δ / 4) / 20) * A) :=
        mul_le_mul_of_nonneg_left hAB hfac
      _ = ((1 - ε) * (1 + (δ / 4) / 20)) * A := (mul_assoc _ _ _).symm
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hratio hA.le
      _ = A := one_mul A
  have hprod : (1 - ε) ^ 3 * U ≤ L := by
    calc
      _ = ((1 - ε) * k₂) * ((1 - ε) * y ^ 48) * ((1 - ε) * B) := by
        dsimp only [U]
        ring
      _ ≤ L := mul_le_mul
        (mul_le_mul hkClose hxClose (mul_nonneg hfac (pow_nonneg hy.le _)) hk₁)
        hBClose (mul_nonneg hfac hB) (mul_nonneg hk₁ (pow_nonneg hx _))
  have hcoeff : 1 - δ / 2 ≤ (1 - ε) ^ 3 := by
    have hbern : 1 - 3 * ε ≤ (1 - ε) ^ 3 := by
      simpa only [Nat.cast_ofNat, sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith only [hfac]) 3
    refine le_trans ?_ hbern
    dsimp only [ε]
    linarith only [hδ]
  have hUnonneg : 0 ≤ U := mul_nonneg (mul_nonneg hk₂ (pow_nonneg hy.le _)) hB
  have hlow : (1 - δ / 2) * U ≤ L :=
    (mul_le_mul_of_nonneg_right hcoeff hUnonneg).trans hprod
  have hhalf : U / 2 ≤ μ := by
    calc
      U / 2 = (1 / 2 : ℝ) * U := by ring
      _ ≤ (1 - δ / 2) * U :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ']) hUnonneg
      _ ≤ μ := hlow.trans hL
  have hbudget : (δ / 2) * U ≤ δ * μ := by
    rw [show (δ / 2) * U = δ * (U / 2) by ring]
    exact mul_le_mul_of_nonneg_left hhalf hδ.le
  constructor
  · intro w hwL hwU
    change L ≤ w at hwL
    change w ≤ U at hwU
    have hgap : U - L ≤ (δ / 2) * U :=
      sub_le_comm.mp (by simpa only [sub_mul, one_mul] using hlow)
    have hdist : |w - μ| ≤ U - L := by
      refine abs_le.mpr ⟨?_, sub_le_sub hwU hL⟩
      rw [neg_sub]
      exact sub_le_sub hwL hU
    exact hdist.trans (hgap.trans hbudget)
  · change 2 * (2 * y ^ 48 * B + (K : ℝ) * 96 * y ^ 47 * B + ε * U) ≤ δ * μ
    have htop : 2 * y ^ 48 * B ≤ ε * U := by
      have htwo : 2 ≤ ε * k₂ := (show (2 : ℝ) ≤ 3 by norm_num).trans hk₃
      calc
        _ ≤ (ε * k₂) * y ^ 48 * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo (pow_nonneg hy.le _)) hB
        _ = ε * U := by dsimp only [U]; ring
    have hfill : (K : ℝ) * 96 * y ^ 47 * B ≤ ε * U := by
      calc
        _ ≤ k₂ * (ε * y) * y ^ 47 * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul hKk hf96 (by norm_num) hk₂)
              (pow_nonneg hy.le _)) hB
        _ = ε * U := by
          dsimp only [U]
          rw [show y ^ 48 = y ^ 47 * y from pow_succ y 47]
          ring
    calc
      _ ≤ 2 * (ε * U + ε * U + ε * U) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add htop hfill) le_rfl) (by norm_num)
      _ = (6 * ε) * U := by ring
      _ ≤ (δ / 2) * U := mul_le_mul_of_nonneg_right (by
        dsimp only [ε]
        linarith only [hδ]) hUnonneg
      _ ≤ δ * μ := hbudget

end Erdos66.Oracle

/-! ## Counting tagged cyclic pairs and averaging over residues -/

namespace Erdos66.Oracle
open Finset Real
open scoped Classical
noncomputable section

private def carrySlice (Q : ℕ) (D : Set ℕ) (v : ℕ) (S : Set (ℕ × ℕ)) (e : Fin 2) :
    Finset Point :=
  ((HasAntidiagonal.antidiagonal (v + e.val * Q)).filter
    (fun p : ℕ × ℕ ↦ p.1 ∈ D ∧ p.2 ∈ D ∧ p ∈ S)).map
      ⟨fun p ↦ (p, e), fun _ _ h ↦ congrArg Prod.fst h⟩

private theorem mem_carrySlice {Q v : ℕ} {D : Set ℕ} {S : Set (ℕ × ℕ)}
    {e : Fin 2} {p : Point} :
    p ∈ carrySlice Q D v S e ↔ (PairAt Q D v p ∧ p.1 ∈ S) ∧ p.2 = e := by
  rw [carrySlice, mem_map, PairAt]
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    obtain ⟨hsum, hx, hy, hS⟩ := mem_filter.mp hxy
    exact ⟨⟨⟨hx, hy, HasAntidiagonal.mem_antidiagonal.mp hsum⟩, hS⟩, rfl⟩
  · rintro ⟨⟨⟨hx, hy, hsum⟩, hS⟩, he⟩
    subst e
    exact ⟨p.1, mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hsum, hx, hy, hS⟩,
      rfl⟩

private theorem carry_union_coe (Q : ℕ) (D : Set ℕ) (v : ℕ) (S : Set (ℕ × ℕ)) :
    (((univ : Finset (Fin 2)).biUnion (carrySlice Q D v S)) : Set Point) =
      {p : Point | PairAt Q D v p ∧ p.1 ∈ S} := by
  ext p
  change p ∈ (univ : Finset (Fin 2)).biUnion (carrySlice Q D v S) ↔ _
  constructor
  · intro hp
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hp
    exact (mem_carrySlice.mp he).1
  · intro hp
    exact mem_biUnion.mpr ⟨p.2, mem_univ _, mem_carrySlice.mpr ⟨hp, rfl⟩⟩

private theorem carrySlice_card (Q : ℕ) (D : Set ℕ) (v : ℕ) (S : Set (ℕ × ℕ)) (e : Fin 2) :
    (carrySlice Q D v S e).card =
      pairConv (fun p ↦ indicatorOne D p.1 * indicatorOne D p.2 *
        Set.indicator S (Function.const (ℕ × ℕ) 1) p) (v + e.val * Q) := by
  rw [carrySlice, card_map, pairConv, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hx : p.1 ∈ D <;> by_cases hy : p.2 ∈ D <;> by_cases hs : p ∈ S <;>
    simp [indicatorOne, hx, hy, hs]

theorem marked_eq {Q v : ℕ} {D : Set ℕ} (S : Set (ℕ × ℕ)) :
    marked Q D v S = {p : Point | PairAt Q D v p ∧ p.1 ∈ S}.ncard := by
  -- The carry tags distinguish the two slices even when Q is zero.
  have hd : Set.PairwiseDisjoint ((univ : Finset (Fin 2)) : Set (Fin 2))
      (carrySlice Q D v S) := by
    intro e _ e' _ hne
    refine disjoint_left.mpr fun p hp hp' ↦ ?_
    exact hne ((mem_carrySlice.mp hp).2.symm.trans (mem_carrySlice.mp hp').2)
  rw [← carry_union_coe Q D v S, Set.ncard_coe_finset, card_biUnion hd, Fin.sum_univ_two]
  simp only [carrySlice_card, marked, cycPairConv, Fin.val_zero,
    show (1 : Fin 2).val = 1 from rfl, zero_mul, add_zero, one_mul]

theorem pairAt_finite (Q : ℕ) (D : Set ℕ) (v : ℕ) : {p : Point | PairAt Q D v p}.Finite := by
  refine (finite_toSet ((univ : Finset (Fin 2)).biUnion (carrySlice Q D v Set.univ))).subset ?_
  intro p hp
  rw [carry_union_coe]
  exact ⟨hp, Set.mem_univ _⟩

private theorem marked_univ (Q v : ℕ) (D : Set ℕ) :
    marked Q D v Set.univ = cycConv Q D D v := by
  simp only [marked, cycPairConv, cycConv, pairConv, sumConv, Set.indicator_univ,
    Function.const_apply, mul_one]

private theorem cycConv_sum {Q : ℕ} {D : Set ℕ} (hQ : 0 < Q) (hD : ∀ x ∈ D, x < Q) :
    (∑ v ∈ range Q, cycConv Q D D v) = D.ncard ^ 2 := by
  have hfin : D.Finite := (Set.finite_lt_nat Q).subset (fun x hx ↦ hD x hx)
  let pairs := hfin.toFinset ×ˢ hfin.toFinset
  let residue : ℕ × ℕ → ℕ := fun xy ↦ (xy.1 + xy.2) % Q
  have hpairmem (p : ℕ × ℕ) : p ∈ pairs ↔ p.1 ∈ D ∧ p.2 ∈ D := by
    simp only [pairs, mem_product, hfin.mem_toFinset]
  have hcount (v : ℕ) (hv : v ∈ range Q) :
      cycConv Q D D v = (pairs.filter fun xy ↦ residue xy = v).card := by
    rw [← marked_univ Q v D, marked_eq, ← Set.ncard_coe_finset]
    have hvlt := mem_range.mp hv
    refine Set.ncard_congr (fun (p : Point) _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      have hp' : PairAt Q D v p := hp.1
      refine mem_filter.mpr ⟨(hpairmem p.1).mpr ⟨hp'.1, hp'.2.1⟩, ?_⟩
      change (p.1.1 + p.1.2) % Q = v
      rw [hp'.2.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    · intro p p' hp hp' heq
      have hp₁ : PairAt Q D v p := hp.1
      have hp₂ : PairAt Q D v p' := hp'.1
      have he : v + p.2.val * Q = v + p'.2.val * Q := by
        rw [← hp₁.2.2, ← hp₂.2.2, heq]
      exact Prod.ext heq (Fin.ext (Nat.eq_of_mul_eq_mul_right hQ (Nat.add_left_cancel he)))
    · intro p hp
      obtain ⟨hp, hr⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := (hpairmem p).mp hp
      have hxQ := hD p.1 hx
      have hyQ := hD p.2 hy
      have he : (p.1 + p.2) / Q < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hr' : (p.1 + p.2) % Q = v := hr
      have hs : p.1 + p.2 = v + ((p.1 + p.2) / Q) * Q := by
        rw [mul_comm _ Q, ← hr', Nat.mod_add_div]
      exact ⟨(p, ⟨(p.1 + p.2) / Q, he⟩), ⟨⟨hx, hy, hs⟩, Set.mem_univ _⟩, rfl⟩
  calc
    (∑ v ∈ range Q, cycConv Q D D v) =
        ∑ v ∈ range Q, (pairs.filter fun xy ↦ residue xy = v).card :=
      sum_congr rfl hcount
    _ = pairs.card := (card_eq_sum_card_fiberwise (f := residue) (s := pairs) (t := range Q)
      (fun xy _ ↦ mem_range.mpr (Nat.mod_lt (xy.1 + xy.2) hQ))).symm
    _ = D.ncard ^ 2 := by
      unfold pairs
      rw [card_product, ← Set.ncard_eq_toFinset_card D hfin, pow_two]

theorem mean_bounds {Q : ℕ} {D : Set ℕ} {l u : ℝ} (hQ : 0 < Q) (hD : ∀ x ∈ D, x < Q)
    (h : ∀ v < Q, l ≤ (cycConv Q D D v : ℝ) ∧ (cycConv Q D D v : ℝ) ≤ u) :
    l ≤ mean Q D ∧ mean Q D ≤ u := by
  have hsum : (∑ v ∈ range Q, (cycConv Q D D v : ℝ)) = (D.ncard : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, cycConv_sum hQ hD, Nat.cast_pow]
  have hl : (∑ _ ∈ range Q, l) ≤ ∑ v ∈ range Q, (cycConv Q D D v : ℝ) :=
    sum_le_sum fun v hv ↦ (h v (mem_range.mp hv)).1
  have hu : (∑ v ∈ range Q, (cycConv Q D D v : ℝ)) ≤ ∑ _ ∈ range Q, u :=
    sum_le_sum fun v hv ↦ (h v (mem_range.mp hv)).2
  rw [sum_const, card_range, nsmul_eq_mul, hsum] at hl hu
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  unfold mean
  exact ⟨(le_div_iff₀ hQ').mpr (by simpa only [mul_comm (Q : ℝ) l] using hl),
    (div_le_iff₀ hQ').mpr (by simpa only [mul_comm (Q : ℝ) u] using hu)⟩

end
end Erdos66.Oracle

/-! ## Rejected mass and endpoint degrees -/

namespace Erdos66.Oracle

open Finset
open scoped Classical

noncomputable section

private def pointRow (Q : ℕ) (D : Set ℕ) (v : ℕ) : Finset Point :=
  ((range Q ×ˢ range Q) ×ˢ (univ : Finset (Fin 2))).filter (PairAt Q D v)

private theorem mem_pointRow {Q v : ℕ} {D : Set ℕ} (hD : ∀ x ∈ D, x < Q) {p : Point} :
    p ∈ pointRow Q D v ↔ PairAt Q D v p := by
  constructor
  · intro hp
    exact (mem_filter.mp hp).2
  · intro hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (hD _ hp.1), mem_range.mpr (hD _ hp.2.1)⟩, mem_univ _⟩, hp⟩

private def labelKey {T : ℕ} (τ : ℕ → Fin T) (p : Point) : Fin T × Fin T × Fin 2 :=
  (τ p.1.1, τ p.1.2, p.2)

private theorem table_eq_fiber_card {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hD : ∀ x ∈ D, x < Q) (a b : Fin T) (e : Fin 2) :
    table Q D τ v a b e = ((pointRow Q D v).filter fun p => labelKey τ p = (a, b, e)).card := by
  rw [table, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun xy _ => (xy, e)) ?_ ?_ ?_
  · intro xy hxy
    exact mem_filter.mpr ⟨(mem_pointRow hD).mpr ⟨hxy.1, hxy.2.1, hxy.2.2.1⟩,
      Prod.ext hxy.2.2.2.1 (Prod.ext hxy.2.2.2.2 rfl)⟩
  · intro xy _ yz _ h
    exact congrArg Prod.fst h
  · intro p hp
    obtain ⟨hrow, hkey⟩ := mem_filter.mp hp
    obtain ⟨hx, hy, hsum⟩ := (mem_pointRow hD).mp hrow
    have ha : τ p.1.1 = a := congrArg Prod.fst hkey
    have hb : τ p.1.2 = b := congrArg (fun z => z.2.1) hkey
    have he : p.2 = e := congrArg (fun z => z.2.2) hkey
    exact ⟨p.1, ⟨hx, hy, hsum.trans (congrArg (fun k : Fin 2 => v + k.val * Q) he), ha, hb⟩,
      Prod.ext rfl he.symm⟩

/-- Partition a row filtered by a label predicate into its label and carry fibers. -/
private theorem card_pointRow_filter {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hD : ∀ x ∈ D, x < Q) (P : Fin T → Fin T → Prop) :
    ((pointRow Q D v).filter fun p => P (τ p.1.1) (τ p.1.2)).card =
      ∑ a, ∑ b, if P a b then ∑ e, table Q D τ v a b e else 0 := by
  let S := (pointRow Q D v).filter fun p => P (τ p.1.1) (τ p.1.2)
  have hsum : S.card = ∑ z : Fin T × Fin T × Fin 2, (S.filter fun p => labelKey τ p = z).card :=
    Finset.card_eq_sum_card_fiberwise (f := labelKey τ) (t := univ) (fun _ _ => mem_univ _)
  have hlabels (p : Point) (a b : Fin T) (e : Fin 2) (hk : labelKey τ p = (a, b, e)) :
      P (τ p.1.1) (τ p.1.2) ↔ P a b := by
    have ha : τ p.1.1 = a := congrArg Prod.fst hk
    have hb : τ p.1.2 = b := congrArg (fun z => z.2.1) hk
    rw [ha, hb]
  change S.card = _
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : P a b
  · rw [ite_eq_left hab]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [table_eq_fiber_card (τ := τ) (v := v) hD a b e]
    apply congrArg Finset.card
    ext p
    simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hk⟩ => ⟨hp, hk⟩,
      fun ⟨hp, hk⟩ => ⟨⟨hp, (hlabels p a b e hk).mpr hab⟩, hk⟩⟩
  · have hzero (e : Fin 2) : (S.filter fun p => labelKey τ p = (a, b, e)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hp
      exact hab ((hlabels p a b e hk).mp (Finset.mem_filter.mp hp).2)
    simp only [ite_eq_right hab, hzero, Finset.sum_const_zero]

private theorem degree_eq_card {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hD : ∀ x ∈ D, x < Q) (a : Fin T) :
    deg (table Q D τ v) a = ((pointRow Q D v).filter fun p => τ p.1.1 = a).card := by
  have he := (card_pointRow_filter (v := v) (τ := τ) hD (fun b _ => b = a)).symm
  refine Eq.trans ?_ (he.trans ?_)
  · simp [deg, Finset.sum_ite_eq']
  · apply congrArg Finset.card
    ext p
    simp only [mem_filter]

private theorem collision_iff_not_clean {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hQ : 0 < Q) (hD : ∀ x ∈ D, x < Q) {p : Point} (hp : PairAt Q D v p) :
    Collision Q D τ v p ↔
      ¬ (τ p.1.1 ≠ τ p.1.2 ∧ deg (table Q D τ v) (τ p.1.1) = 1) := by
  let A := (pointRow Q D v).filter fun q => τ q.1.1 = τ p.1.1
  have hpA : p ∈ A := mem_filter.mpr ⟨(mem_pointRow hD).mpr hp, rfl⟩
  rw [degree_eq_card (v := v) (τ := τ) hD]
  change Collision Q D τ v p ↔ ¬ (τ p.1.1 ≠ τ p.1.2 ∧ A.card = 1)
  constructor
  · intro hc hclean
    rcases hc with hdiag | ⟨x, y, e, hx, hy, hsum, hne, hlabel⟩
    · exact hclean.1 hdiag
    · have hqA : ((x, y), e) ∈ A := mem_filter.mpr
        ⟨(mem_pointRow hD).mpr ⟨hx, hy, hsum⟩, hlabel⟩
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hclean.2
      rw [hq] at hpA hqA
      have he := (mem_singleton.mp hqA).trans (mem_singleton.mp hpA).symm
      rcases hne with hx' | hy'
      · exact hx' (congrArg (fun r : Point => r.1.1) he)
      · exact hy' (congrArg (fun r : Point => r.1.2) he)
  · intro hnot
    by_cases hdiag : τ p.1.1 = τ p.1.2
    · exact Or.inl hdiag
    right
    have hex : ∃ q ∈ A, q ≠ p := by
      apply Classical.byContradiction
      intro hn
      apply hnot
      refine ⟨hdiag, ?_⟩
      have hsingle : A = {p} := by
        ext q
        constructor
        · intro hq
          apply mem_singleton.mpr
          exact Classical.byContradiction (fun hne => hn ⟨q, hq, hne⟩)
        · intro hq
          rw [mem_singleton.mp hq]
          exact hpA
      rw [hsingle, Finset.card_singleton]
    obtain ⟨q, hq, hne⟩ := hex
    obtain ⟨hqRow, hqLabel⟩ := Finset.mem_filter.mp hq
    have hqAt := (mem_pointRow hD).mp hqRow
    refine ⟨q.1.1, q.1.2, q.2, hqAt.1, hqAt.2.1, hqAt.2.2, ?_, hqLabel⟩
    apply Classical.byContradiction
    intro hn
    have hx : q.1.1 = p.1.1 := Classical.byContradiction (fun h => hn (Or.inl h))
    have hy : q.1.2 = p.1.2 := Classical.byContradiction (fun h => hn (Or.inr h))
    apply hne
    refine Prod.ext (Prod.ext hx hy) (Fin.ext ?_)
    apply Nat.eq_of_mul_eq_mul_right hQ
    apply Nat.add_left_cancel (n := v)
    calc
      v + q.2.val * Q = q.1.1 + q.1.2 := hqAt.2.2.symm
      _ = p.1.1 + p.1.2 := by rw [hx, hy]
      _ = v + p.2.val * Q := hp.2.2

private theorem rejected_eq_badOne {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hv : v < Q) (hD : ∀ x ∈ D, x < Q) :
    (rejected Q D τ v).ncard = LabelTable.badOne (table Q D τ v) := by
  let L := table Q D τ v
  let firstBad (a b : Fin T) : Prop := ¬ (a ≠ b ∧ deg L a = 1)
  have he := card_pointRow_filter (v := v) (τ := τ) hD firstBad
  refine Eq.trans ?_ (he.trans ?_)
  · rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext p
    simp only [rejected, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_pointRow hD]
    exact and_congr_right fun hp => collision_iff_not_clean (Nat.zero_le v |>.trans_lt hv) hD hp
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change _ = if a ≠ b ∧ deg L a = 1 then 0 else ∑ e, L a b e
    by_cases h : a ≠ b ∧ deg L a = 1
    · rw [ite_eq_right (not_not.mpr h : ¬ firstBad a b), ite_eq_left h]
    · rw [ite_eq_left (show firstBad a b from h), ite_eq_right h]

private theorem bad_eq_badTwo {T : ℕ} (L : Row T) : bad L = LabelTable.badTwo L := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change _ = if a ≠ b ∧ deg L a = 1 ∧ deg L b = 1 then 0 else ∑ e, L a b e
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_not]

/-- Every diagonal label cell is counted from both ends. Subtracting that
overlap sharpens the transfer from the block estimate to the oracle. -/
theorem bad_with_diagonal {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T}
    (hv : v < Q) (hD : ∀ x ∈ D, x < Q) :
    bad (table Q D τ v) + LabelTable.diagonal (table Q D τ v) ≤
      2 * (rejected Q D τ v).ncard := by
  rw [bad_eq_badTwo, rejected_eq_badOne hv hD]
  apply LabelTable.badTwo_add_diagonal_le_two_mul_badOne
  have hf : D.Finite := (Set.finite_lt_nat Q).subset (fun x hx => hD x hx)
  have he : table Q D τ v = LabelTable.cyclic Q hf.toFinset τ v := by
    funext a b e
    simp only [table, LabelTable.cyclic_eq_ncard, Set.Finite.mem_toFinset]
  rw [he]
  exact LabelTable.w_cyclic_symm _ _ _ _

theorem bad_sandwich {T Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T} (hv : v < Q) (hD : ∀ x ∈ D, x < Q) :
    (rejected Q D τ v).ncard ≤ bad (table Q D τ v) ∧
    bad (table Q D τ v) ≤ 2 * (rejected Q D τ v).ncard := by
  refine ⟨?_, (Nat.le_add_right _ _).trans (bad_with_diagonal hv hD)⟩
  rw [bad_eq_badTwo, rejected_eq_badOne hv hD]
  exact LabelTable.badOne_le_badTwo _

/-- Refinement embeds the points of a refined degree into the original degree. -/
theorem degree_refine {T U Q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T} {σ : ℕ → Fin U}
    (hD : ∀ x ∈ D, x < Q) (f : Fin U → Fin T) (hf : ∀ x, f (σ x) = τ x)
    (a : Fin U) : deg (table Q D σ v) a ≤ deg (table Q D τ v) (f a) := by
  rw [degree_eq_card (v := v) (τ := σ) hD, degree_eq_card (v := v) (τ := τ) hD]
  refine Finset.card_le_card ?_
  intro p hp
  obtain ⟨hrow, hlabel⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hrow, (hf p.1.1).symm.trans (congrArg f hlabel)⟩

end
end Erdos66.Oracle

namespace Erdos66.Oracle
open Finset Real
open scoped Classical

/-- Charge each rejected pair to a quotient boundary, a filler boundary, or an interior collision. -/
theorem rejected_le {T Q q v : ℕ} {D : Set ℕ} {τ : ℕ → Fin T} (hD : ∀ x ∈ D, x < Q)
    (J : ℕ → Fin 32 → ℕ) (H : ℕ → Fin 16 → ℕ)
    (hc : ∀ x < Q, ∀ y < Q, ∀ e : ℕ, e ≤ 1 → x + y = v + e * Q →
      (x / q < v / q → e = 0) ∧ (v / q < x / q → e = 1))
    {a b d : ℝ}
    (ha : (marked Q D v {p | p.1 / q = v / q} : ℝ) ≤ a)
    (hb : (marked Q D v {p | (p.1 / q < v / q ∧
          ((∃ j, J (p.1 % q) j = J (v % q) j) ∨ (∃ i, H (p.1 % q) i = H (v % q) i))) ∨
        (v / q < p.1 / q ∧ ((∃ j, J (p.1 % q) j = J ((v + Q) % q) j) ∨
          (∃ i, H (p.1 % q) i = H ((v + Q) % q) i)))} : ℝ) ≤ b)
    (hd : ({p : Point | p.1.1 ∈ D ∧ p.1.2 ∈ D ∧ p.1.1 + p.1.2 = v + p.2.val * Q ∧
          p.1.1 / q ≠ v / q ∧ (∀ j, J (p.1.1 % q) j ≠ J ((v + p.2.val * Q) % q) j) ∧
          (∀ i, H (p.1.1 % q) i ≠ H ((v + p.2.val * Q) % q) i) ∧
          Collision Q D τ v p}.ncard : ℝ) ≤ d) :
    ((rejected Q D τ v).ncard : ℝ) ≤ a + b + d := by
  let hit (x w : ℕ) : Prop := (∃ j, J x j = J w j) ∨ (∃ i, H x i = H w i)
  let quotient : Set (ℕ × ℕ) := {p | p.1 / q = v / q}
  let filler : Set (ℕ × ℕ) := {p |
    (p.1 / q < v / q ∧ hit (p.1 % q) (v % q)) ∨
      (v / q < p.1 / q ∧ hit (p.1 % q) ((v + Q) % q))}
  let A : Set Point := {p | PairAt Q D v p ∧ p.1 ∈ quotient}
  let B : Set Point := {p | PairAt Q D v p ∧ p.1 ∈ filler}
  let C : Set Point := {p | PairAt Q D v p ∧ p.1.1 / q ≠ v / q ∧
    (∀ j, J (p.1.1 % q) j ≠ J ((v + p.2.val * Q) % q) j) ∧
    (∀ i, H (p.1.1 % q) i ≠ H ((v + p.2.val * Q) % q) i) ∧ Collision Q D τ v p}
  change (marked Q D v quotient : ℝ) ≤ a at ha
  change (marked Q D v filler : ℝ) ≤ b at hb
  rw [marked_eq quotient] at ha
  rw [marked_eq filler] at hb
  have hC : (C.ncard : ℝ) ≤ d := by
    simpa only [C, PairAt, and_assoc] using hd
  have hcover : rejected Q D τ v ⊆ (A ∪ B) ∪ C := by
    intro p hp
    change PairAt Q D v p ∧ Collision Q D τ v p at hp
    obtain ⟨hpair, hcollision⟩ := hp
    change (p ∈ A ∨ p ∈ B) ∨ p ∈ C
    by_cases hquot : p.1.1 / q = v / q
    · exact Or.inl (Or.inl ⟨hpair, hquot⟩)
    by_cases hhit : hit (p.1.1 % q) ((v + p.2.val * Q) % q)
    · have he : p.2.val ≤ 1 := Nat.le_of_lt_succ p.2.isLt
      have hcarry := hc p.1.1 (hD _ hpair.1) p.1.2 (hD _ hpair.2.1) p.2.val he hpair.2.2
      refine Or.inl (Or.inr ⟨hpair, ?_⟩)
      change (p.1.1 / q < v / q ∧ hit (p.1.1 % q) (v % q)) ∨
        (v / q < p.1.1 / q ∧ hit (p.1.1 % q) ((v + Q) % q))
      rcases lt_or_gt_of_ne hquot with hlt | hgt
      · exact Or.inl ⟨hlt, by simpa only [hcarry.1 hlt, zero_mul, add_zero] using hhit⟩
      · exact Or.inr ⟨hgt, by simpa only [hcarry.2 hgt, one_mul] using hhit⟩
    · refine Or.inr ⟨hpair, hquot, ?_, ?_, hcollision⟩
      · exact fun j hj => hhit (Or.inl ⟨j, hj⟩)
      · exact fun i hi => hhit (Or.inr ⟨i, hi⟩)
  have hfinite : ((A ∪ B) ∪ C).Finite := by
    refine (pairAt_finite Q D v).subset ?_
    intro p hp
    change (p ∈ A ∨ p ∈ B) ∨ p ∈ C at hp
    rcases hp with (hp | hp) | hp <;> exact hp.1
  have hcard : (rejected Q D τ v).ncard ≤ A.ncard + B.ncard + C.ncard := by
    calc
      _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfinite
      _ ≤ (A ∪ B).ncard + C.ncard := Set.ncard_union_le (A ∪ B) C
      _ ≤ A.ncard + B.ncard + C.ncard :=
        Nat.add_le_add_right (Set.ncard_union_le A B) C.ncard
  calc
    ((rejected Q D τ v).ncard : ℝ) ≤ (A.ncard : ℝ) + (B.ncard : ℝ) + (C.ncard : ℝ) := by
      exact_mod_cast hcard
    _ ≤ a + b + d := add_le_add (add_le_add ha hb) hC

end Erdos66.Oracle
