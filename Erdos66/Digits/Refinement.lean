module

public import Erdos66.Digits.Buffers
public import Erdos66.Digits.Periodic
public import Erdos66.Projection.Translations

/-! # Periodic lifting and weighted bounds for refined labels -/

@[expose] public section

namespace Erdos66

section
set_option autoImplicit false

/-- For any symmetric representation subset family P v ⊆ [0, Q)^2 of size at most K₀, refining base
labels τ₀ : ℕ → Fin T₀ by any hash h : ℕ → Fin H multiplies the number of distinct pair-multisets,
pair-sets, and single-label sets across v < Q by at most (K₀ + 1)^2 K₀^K₀ H^K₀. -/
theorem symmetric_pair_refinement_count :
    ∀ (Q : ℕ), ∀ (K₀ : ℕ), (1 : ℕ) ≤ K₀ → ∀ (T₀ : ℕ), ∀ (H : ℕ), (1 : ℕ) ≤ H → ∀ (τ₀ : ℕ → Fin T₀),
      ∀ (h : ℕ → Fin H), ∀ (P : ℕ → Set (Prod ℕ ℕ)), (∀ (v : ℕ), v < Q → (∀ (xy : Prod ℕ ℕ), xy ∈ P v →
      Prod.fst xy < Q ∧ Prod.snd xy < Q ∧ Prod.mk (Prod.snd xy) (Prod.fst xy) ∈ P v) ∧
      Set.ncard (P v) ≤ K₀) → Set.ncard (Set.ofPred (fun (M1 : Prod (Fin T₀) (Fin H) →
      Prod (Fin T₀) (Fin H) → ℕ) => ∃ (v : ℕ), v < Q ∧ ∀ (ℓ₁ : Prod (Fin T₀) (Fin H)),
      ∀ (ℓ₂ : Prod (Fin T₀) (Fin H)), M1 ℓ₁ ℓ₂ = Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) =>
      xy ∈ P v ∧ Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = ℓ₁ ∧
      Prod.mk (τ₀ (Prod.snd xy)) (h (Prod.snd xy)) = ℓ₂)))) ≤
      Set.ncard (Set.ofPred (fun (L0 : Set (Prod (Fin T₀) (Fin T₀))) => ∃ (v : ℕ), v < Q ∧
      ∀ (ab : Prod (Fin T₀) (Fin T₀)), ab ∈ L0 ↔ ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧
      τ₀ (Prod.fst xy) = Prod.fst ab ∧ τ₀ (Prod.snd xy) =
      Prod.snd ab)) * ((K₀ + (1 : ℕ)) ^ (2 : ℕ) * K₀ ^ K₀ * H ^ K₀) ∧
      Set.ncard (Set.ofPred (fun (L1 : Set (Prod (Prod (Fin T₀) (Fin H)) (Prod (Fin T₀) (Fin H)))) =>
      ∃ (v : ℕ), v < Q ∧ ∀ (ab : Prod (Prod (Fin T₀) (Fin H)) (Prod (Fin T₀) (Fin H))), ab ∈ L1 ↔
      ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧ Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = Prod.fst ab ∧
      Prod.mk (τ₀ (Prod.snd xy)) (h (Prod.snd xy)) = Prod.snd ab)) ≤
      Set.ncard (Set.ofPred (fun (M1 : Prod (Fin T₀) (Fin H) → Prod (Fin T₀) (Fin H) →
      ℕ) => ∃ (v : ℕ), v < Q ∧ ∀ (ℓ₁ : Prod (Fin T₀) (Fin H)),
      ∀ (ℓ₂ : Prod (Fin T₀) (Fin H)), M1 ℓ₁ ℓ₂ = Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) =>
      xy ∈ P v ∧ Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = ℓ₁ ∧
      Prod.mk (τ₀ (Prod.snd xy)) (h (Prod.snd xy)) = ℓ₂)))) ∧
      Set.ncard (Set.ofPred (fun (S1 : Set (Prod (Fin T₀) (Fin H))) => ∃ (v : ℕ), v < Q ∧
      ∀ (a : Prod (Fin T₀) (Fin H)), a ∈ S1 ↔ ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧
      Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = a)) ≤
      Set.ncard (Set.ofPred (fun (S0 : Set (Fin T₀)) => ∃ (v : ℕ), v < Q ∧ ∀ (a : Fin T₀), a ∈ S0 ↔
      ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧ τ₀ (Prod.fst xy) = a)) * ((K₀ + (1 : ℕ)) ^
      (2 : ℕ) * K₀ ^ K₀ * H ^ K₀) :=
  by
  classical
  intro Q K₀ hK₀ T₀ H hH τ₀ h P hP
  let L := Fin T₀ × Fin H
  have : Nonempty (Fin T₀) := ⟨τ₀ 0⟩; have : Nonempty (Fin H) := ⟨⟨0, by omega⟩⟩
  let τ : ℕ → L := fun x => (τ₀ x, h x)
  let L0Of : ℕ → Set (Fin T₀ × Fin T₀) := fun v => Set.ofPred (fun ab => ∃ xy, xy ∈ P v ∧ τ₀ xy.1 = ab.1 ∧ τ₀ xy.2 = ab.2)
  let M1Of : ℕ → L → L → ℕ := fun v ℓ₁ ℓ₂ => Set.ncard (Set.ofPred (fun xy : ℕ × ℕ => xy ∈ P v ∧ τ xy.1 = ℓ₁ ∧ τ xy.2 = ℓ₂))
  let L1Of : ℕ → Set (L × L) := fun v => Set.ofPred (fun ab => ∃ xy, xy ∈ P v ∧ τ xy.1 = ab.1 ∧ τ xy.2 = ab.2)
  let S0Of : ℕ → Set (Fin T₀) := fun v => Set.ofPred (fun a => ∃ xy, xy ∈ P v ∧ τ₀ xy.1 = a)
  let S1Of : ℕ → Set L := fun v => Set.ofPred (fun a => ∃ xy, xy ∈ P v ∧ τ xy.1 = a)
  let M1Set := Set.ofPred (fun M1 : L → L → ℕ => ∃ v < Q, ∀ ℓ₁ ℓ₂, M1 ℓ₁ ℓ₂ = M1Of v ℓ₁ ℓ₂)
  let L0Set := Set.ofPred (fun L0 : Set (Fin T₀ × Fin T₀) => ∃ v < Q, ∀ ab, ab ∈ L0 ↔ ab ∈ L0Of v)
  let L1Set := Set.ofPred (fun L1 : Set (L × L) => ∃ v < Q, ∀ ab, ab ∈ L1 ↔ ab ∈ L1Of v)
  let S0Set := Set.ofPred (fun S0 : Set (Fin T₀) => ∃ v < Q, ∀ a, a ∈ S0 ↔ a ∈ S0Of v)
  let S1Set := Set.ofPred (fun S1 : Set L => ∃ v < Q, ∀ a, a ∈ S1 ↔ a ∈ S1Of v)
  have hM1_eq : M1Set = M1Of '' (Set.ofPred (· < Q)) := Set.ext (fun _ => ⟨fun ⟨v, hv, hM⟩ => ⟨v, hv, funext (fun a => funext (fun b => (hM a b).symm))⟩, fun ⟨v, hv, he⟩ => he ▸ ⟨v, hv, fun _ _ => rfl⟩⟩)
  have hSet_eq : ∀ {α : Type} (F : ℕ → Set α), Set.ofPred (fun S : Set α => ∃ v < Q, ∀ a, a ∈ S ↔ a ∈ F v) = F '' (Set.ofPred (· < Q)) :=
    fun F => Set.ext (fun _ => ⟨fun ⟨v, hv, hF⟩ => ⟨v, hv, Set.ext (fun a => (hF a).symm)⟩, fun ⟨v, hv, he⟩ => he ▸ ⟨v, hv, fun _ => Iff.rfl⟩⟩)
  have hL0_eq : L0Set = L0Of '' (Set.ofPred (· < Q)) := hSet_eq L0Of
  have hL1_eq : L1Set = L1Of '' (Set.ofPred (· < Q)) := hSet_eq L1Of
  have hS0_eq : S0Set = S0Of '' (Set.ofPred (· < Q)) := hSet_eq S0Of
  have hS1_eq : S1Set = S1Of '' (Set.ofPred (· < Q)) := hSet_eq S1Of
  have hP_fin : ∀ v < Q, (P v).Finite := fun v hv =>
    ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)).subset (fun xy hxy => ⟨((hP v hv).1 xy hxy).1, ((hP v hv).1 xy hxy).2.1⟩)
  -- Enumerate any finite set of size ≤ K₀ onto Fin K₀
  have hex_enum : ∀ {α : Type} [Nonempty α] (S : Finset α), S.card ≤ K₀ → ∃ enum : Fin K₀ → α, ∀ x ∈ S, ∃ c : Fin K₀, enum c = x := by
    intro α _ S hSc; let e := S.equivFin
    refine ⟨fun c => if hc : c.val < S.card then (e.symm ⟨c.val, hc⟩).1 else Classical.arbitrary α, fun x hx => ?_⟩
    let i := e ⟨x, hx⟩; refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hSc⟩, ?_⟩
    simp only [i.isLt, ↓reduceDIte]; rw [show (⟨i.val, i.isLt⟩ : Fin S.card) = i from Fin.ext rfl]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  -- Generic fiber-bound helper for images of range Q
  have hfib_bound : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (f : ℕ → α) (g : ℕ → β) (C : ℕ),
      (∀ v₀ < Q, (((Finset.range Q).filter (fun v => f v = f v₀)).image g).card ≤ C) →
      Set.ncard (g '' Set.ofPred (· < Q)) ≤ Set.ncard (f '' Set.ofPred (· < Q)) * C := by
    intro α β _ _ f g C hfc
    have hfg : (g '' Set.ofPred (· < Q)).Finite := (Set.finite_lt_nat Q).image g
    have hff : (f '' Set.ofPred (· < Q)).Finite := (Set.finite_lt_nat Q).image f
    rw [Set.ncard_eq_toFinset_card _ hfg, Set.ncard_eq_toFinset_card _ hff]
    let Fib : α → Finset β := fun a => ((Finset.range Q).filter (fun v => f v = a)).image g
    have hsub : hfg.toFinset ⊆ hff.toFinset.biUnion Fib := by
      intro b hb; rcases (hfg.mem_toFinset).mp hb with ⟨v, hv, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨f v, (hff.mem_toFinset).mpr ⟨v, hv, rfl⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, rfl⟩, rfl⟩⟩
    calc hfg.toFinset.card ≤ (hff.toFinset.biUnion Fib).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ hff.toFinset, (Fib a).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ hff.toFinset, C := Finset.sum_le_sum (fun a ha => by rcases (hff.mem_toFinset).mp ha with ⟨v₀, hv₀, rfl⟩; exact hfc v₀ hv₀)
      _ = hff.toFinset.card * C := by rw [Finset.sum_const, smul_eq_mul]
  let C_fac : ℕ := (K₀ + 1) ^ 2 * K₀ ^ K₀ * H ^ K₀
  -- Part 1: refined pair-multisets over a fixed base pair-set L0Of v₀
  have hpart1 : Set.ncard M1Set ≤ Set.ncard L0Set * C_fac := by
    rw [hM1_eq, hL0_eq]; apply hfib_bound L0Of M1Of C_fac; intro v₀ hv₀
    have hL0_card : (Set.toFinite (L0Of v₀)).toFinset.card ≤ K₀ := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have himg : L0Of v₀ = (fun xy : ℕ × ℕ => (τ₀ xy.1, τ₀ xy.2)) '' P v₀ := Set.ext (fun ab =>
        ⟨fun ⟨xy, h1, h2, h3⟩ => ⟨xy, h1, Prod.ext h2 h3⟩, fun ⟨xy, h1, heq⟩ => ⟨xy, h1, congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩)
      rw [himg]; exact le_trans (Set.ncard_image_le (hP_fin v₀ hv₀)) (hP v₀ hv₀).2
    have : Nonempty (Fin T₀ × Fin T₀) := ⟨(τ₀ 0, τ₀ 0)⟩
    rcases hex_enum (Set.toFinite (L0Of v₀)).toFinset hL0_card with ⟨enum, henum⟩
    let AB := { p : Fin (K₀ + 1) × Fin (K₀ + 1) // p.1.val + 2 * p.2.val ≤ K₀ }
    let Code := Σ p : AB, (Fin p.1.1.val → Fin K₀ × Fin H) × (Fin p.1.2.val → Fin K₀ × Fin H × Fin H)
    let recon : Code → (Fin T₀ × Fin H) → (Fin T₀ × Fin H) → ℕ := fun c ℓ₁ ℓ₂ =>
      (Finset.univ.filter (fun i : Fin c.1.1.1.val => ((enum (c.2.1 i).1).1, (c.2.1 i).2) = ℓ₁ ∧ ((enum (c.2.1 i).1).2, (c.2.1 i).2) = ℓ₂)).card +
      (Finset.univ.filter (fun i : Fin c.1.1.2.val => ((enum (c.2.2 i).1).1, (c.2.2 i).2.1) = ℓ₁ ∧ ((enum (c.2.2 i).1).2, (c.2.2 i).2.2) = ℓ₂)).card +
      (Finset.univ.filter (fun i : Fin c.1.1.2.val => ((enum (c.2.2 i).1).2, (c.2.2 i).2.2) = ℓ₁ ∧ ((enum (c.2.2 i).1).1, (c.2.2 i).2.1) = ℓ₂)).card
    have hsub : (((Finset.range Q).filter (fun v => L0Of v = L0Of v₀)).image M1Of) ⊆ (Finset.univ : Finset Code).image recon := by
      intro M1 hM1; rcases Finset.mem_image.mp hM1 with ⟨v, hv_f, rfl⟩
      have hv := Finset.mem_range.mp (Finset.mem_filter.mp hv_f).1
      have hLv := (Finset.mem_filter.mp hv_f).2
      let Sv := (hP_fin v hv).toFinset
      let Dv := Sv.filter (fun xy => xy.1 = xy.2); let Ov := Sv.filter (fun xy => xy.1 < xy.2); let OSw := Ov.image Prod.swap
      have hpart : Sv = Dv ∪ (Ov ∪ OSw) := by
        ext xy; simp only [Finset.mem_union, Dv, Ov, OSw, Finset.mem_filter, Finset.mem_image, Sv, Set.Finite.mem_toFinset]
        constructor
        · intro hm; rcases lt_trichotomy xy.1 xy.2 with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hm, hlt⟩)
          · exact Or.inl ⟨hm, heq⟩
          · exact Or.inr (Or.inr ⟨(xy.2, xy.1), ⟨((hP v hv).1 xy hm).2.2, hgt⟩, rfl⟩)
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩ | ⟨ab, ⟨hm, _⟩, rfl⟩); exact hm; exact hm; exact ((hP v hv).1 ab hm).2.2
      have hd1 : Disjoint Ov OSw := Finset.disjoint_left.mpr (fun xy h1 h2 => by
        rcases Finset.mem_image.mp h2 with ⟨ab, hab, rfl⟩; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp hab).2; dsimp at *; omega)
      have hd2 : Disjoint Dv (Ov ∪ OSw) := Finset.disjoint_left.mpr (fun xy h1 h2 => by
        have heq := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · have := (Finset.mem_filter.mp h2a).2; omega
        · rcases Finset.mem_image.mp h2b with ⟨ab, hab, rfl⟩; have := (Finset.mem_filter.mp hab).2; dsimp at heq; omega)
      have hsum : Dv.card + 2 * Ov.card = Sv.card := by
        rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective Ov Prod.swap_injective]; ring
      have hSv_le : Sv.card ≤ K₀ := by rw [← Set.ncard_eq_toFinset_card (P v) (hP_fin v hv)]; exact (hP v hv).2
      let pab : AB := ⟨(⟨Dv.card, by omega⟩, ⟨Ov.card, by omega⟩), by dsimp; omega⟩
      let eD := Dv.equivFin; let eO := Ov.equivFin
      have hpick : ∀ xy ∈ Sv, ∃ c : Fin K₀, enum c = (τ₀ xy.1, τ₀ xy.2) := fun xy hxy =>
        henum _ ((Set.toFinite (L0Of v₀)).mem_toFinset.mpr (by rw [← hLv]; exact ⟨xy, (hP_fin v hv).mem_toFinset.mp hxy, rfl, rfl⟩))
      let fD : Fin pab.1.1.val → Fin K₀ × Fin H := fun i => (Classical.choose (hpick (eD.symm i).1 (Finset.mem_filter.mp (eD.symm i).2).1), h (eD.symm i).1.1)
      let fO : Fin pab.1.2.val → Fin K₀ × Fin H × Fin H := fun i => (Classical.choose (hpick (eO.symm i).1 (Finset.mem_filter.mp (eO.symm i).2).1), h (eO.symm i).1.1, h (eO.symm i).1.2)
      refine Finset.mem_image.mpr ⟨⟨pab, fD, fO⟩, Finset.mem_univ _, funext (fun ℓ₁ => funext (fun ℓ₂ => ?_))⟩
      have hMf : (Set.ofPred (fun xy : ℕ × ℕ => xy ∈ P v ∧ τ xy.1 = ℓ₁ ∧ τ xy.2 = ℓ₂)).Finite := (hP_fin v hv).subset (fun _ h => h.1)
      change _ = Set.ncard (Set.ofPred (fun xy : ℕ × ℕ => xy ∈ P v ∧ τ xy.1 = ℓ₁ ∧ τ xy.2 = ℓ₂))
      rw [Set.ncard_eq_toFinset_card _ hMf, show hMf.toFinset = Sv.filter (fun xy => τ xy.1 = ℓ₁ ∧ τ xy.2 = ℓ₂) by ext xy; simp [Set.Finite.mem_toFinset, Sv]; tauto,
          hpart, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
          Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1), ← add_assoc]
      dsimp only [recon]; congr 1
      · congr 1
        · apply Finset.card_bij (fun i _ => (eD.symm i).1)
          · intro i hi; have hc := (Finset.mem_filter.mp hi).2; have hd := (eD.symm i).2; have heq := (Finset.mem_filter.mp hd).2
            dsimp only [fD] at hc; rw [Classical.choose_spec (hpick _ (Finset.mem_filter.mp hd).1)] at hc
            exact Finset.mem_filter.mpr ⟨hd, hc.1, by have h2 := hc.2; rw [← heq] at h2 ⊢; exact h2⟩
          · intro i₁ _ i₂ _ h; exact eD.symm.injective (Subtype.ext h)
          · intro xy hxy; have hd := (Finset.mem_filter.mp hxy).1; have hc := (Finset.mem_filter.mp hxy).2
            let i := eD ⟨xy, hd⟩; have hb : (eD.symm i).1 = xy := congrArg Subtype.val (eD.symm_apply_apply ⟨xy, hd⟩)
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hb⟩
            dsimp only [fD]; rw [Classical.choose_spec (hpick _ (Finset.mem_filter.mp (eD.symm i).2).1), hb]
            exact ⟨hc.1, by rw [(Finset.mem_filter.mp hd).2]; exact hc.2⟩
        · apply Finset.card_bij (fun i _ => (eO.symm i).1)
          · intro i hi; have hc := (Finset.mem_filter.mp hi).2; have ho := (eO.symm i).2
            dsimp only [fO] at hc; rw [Classical.choose_spec (hpick _ (Finset.mem_filter.mp ho).1)] at hc
            exact Finset.mem_filter.mpr ⟨ho, hc⟩
          · intro i₁ _ i₂ _ h; exact eO.symm.injective (Subtype.ext h)
          · intro xy hxy; have ho := (Finset.mem_filter.mp hxy).1; let i := eO ⟨xy, ho⟩
            have hb : (eO.symm i).1 = xy := congrArg Subtype.val (eO.symm_apply_apply ⟨xy, ho⟩)
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hb⟩
            dsimp only [fO]; rw [Classical.choose_spec (hpick _ (Finset.mem_filter.mp (eO.symm i).2).1), hb]; exact (Finset.mem_filter.mp hxy).2
      · apply Finset.card_bij (fun i _ => Prod.swap (eO.symm i).1)
        · intro i hi; have hc := (Finset.mem_filter.mp hi).2; have ho := (eO.symm i).2
          dsimp only [fO] at hc; rw [Classical.choose_spec (hpick _ (Finset.mem_filter.mp ho).1)] at hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(eO.symm i).1, ho, rfl⟩, hc⟩
        · intro i₁ _ i₂ _ h; exact eO.symm.injective (Subtype.ext (Prod.swap_injective h))
        · intro xy hxy; rcases Finset.mem_image.mp (Finset.mem_filter.mp hxy).1 with ⟨ab, hab, rfl⟩
          let i := eO ⟨ab, hab⟩; have hb : (eO.symm i).1 = ab := congrArg Subtype.val (eO.symm_apply_apply ⟨ab, hab⟩)
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, by rw [hb]⟩
          dsimp only [fO]; rw [Classical.choose_spec (hpick _ (Finset.mem_filter.mp (eO.symm i).2).1), hb]; exact (Finset.mem_filter.mp hxy).2
    have hcard : Fintype.card Code ≤ C_fac := by
      rw [Fintype.card_sigma]
      have ht : ∀ p : AB, Fintype.card ((Fin p.1.1.val → Fin K₀ × Fin H) × (Fin p.1.2.val → Fin K₀ × Fin H × Fin H)) ≤ K₀ ^ K₀ * H ^ K₀ := fun p => by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        rw [show (K₀ * H) ^ p.1.1.val * (K₀ * (H * H)) ^ p.1.2.val = K₀ ^ (p.1.1.val + p.1.2.val) * H ^ (p.1.1.val + 2 * p.1.2.val) by
          rw [show 2 * p.1.2.val = p.1.2.val + p.1.2.val by omega, mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by have := p.2; omega)) (Nat.pow_le_pow_right (by omega) p.2)
      calc ∑ p : AB, Fintype.card ((Fin p.1.1.val → Fin K₀ × Fin H) × (Fin p.1.2.val → Fin K₀ × Fin H × Fin H))
          ≤ ∑ _ : AB, (K₀ ^ K₀ * H ^ K₀) := Finset.sum_le_sum (fun p _ => ht p)
        _ = Fintype.card AB * (K₀ ^ K₀ * H ^ K₀) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (K₀ + 1) ^ 2 * (K₀ ^ K₀ * H ^ K₀) := Nat.mul_le_mul_right _ (by simpa [Fintype.card_prod, Fintype.card_fin, sq] using Fintype.card_subtype_le (fun p : Fin (K₀ + 1) × Fin (K₀ + 1) => p.1.val + 2 * p.2.val ≤ K₀))
        _ = C_fac := by dsimp only [C_fac]; ring
    calc (((Finset.range Q).filter (fun v => L0Of v = L0Of v₀)).image M1Of).card
        ≤ ((Finset.univ : Finset Code).image recon).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
      _ = Fintype.card Code := Finset.card_univ
      _ ≤ C_fac := hcard
  have hpart2 : Set.ncard L1Set ≤ Set.ncard M1Set := by
    let supp : (L → L → ℕ) → Set (L × L) := fun M => Set.ofPred (fun ab => 0 < M ab.1 ab.2)
    have himg : L1Set = supp '' M1Set := by
      rw [hL1_eq, hM1_eq, ← Set.image_comp]; apply Set.image_congr; intro v hv; ext ab
      simp only [Function.comp_apply, supp, M1Of, L1Of, Set.mem_ofPred_eq]
      have hfin : (Set.ofPred (fun xy : ℕ × ℕ => xy ∈ P v ∧ τ xy.1 = ab.1 ∧ τ xy.2 = ab.2)).Finite := (hP_fin v hv).subset (fun _ h => h.1)
      rw [Set.ncard_pos hfin]; exact ⟨fun ⟨xy, h⟩ => ⟨xy, h⟩, fun ⟨xy, h⟩ => ⟨xy, h⟩⟩
    rw [himg]; exact Set.ncard_image_le (by rw [hM1_eq]; exact (Set.finite_lt_nat Q).image M1Of)
  -- Part 3: refined single-label sets over a fixed base single-label set S0Of v₀
  have hpart3 : Set.ncard S1Set ≤ Set.ncard S0Set * C_fac := by
    rw [hS1_eq, hS0_eq]; apply hfib_bound S0Of S1Of C_fac; intro v₀ hv₀
    have hS0_card : (Set.toFinite (S0Of v₀)).toFinset.card ≤ K₀ := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), show S0Of v₀ = (fun xy : ℕ × ℕ => τ₀ xy.1) '' P v₀ by ext a; simp [S0Of]]
      exact le_trans (Set.ncard_image_le (hP_fin v₀ hv₀)) (hP v₀ hv₀).2
    rcases hex_enum (Set.toFinite (S0Of v₀)).toFinset hS0_card with ⟨enum, henum⟩
    let CodeS := Σ a : Fin (K₀ + 1), (Fin a.val → Fin K₀ × Fin H)
    let reconS : CodeS → Set (Fin T₀ × Fin H) := fun c => Set.ofPred (fun x => ∃ i : Fin c.1.val, (enum (c.2 i).1, (c.2 i).2) = x)
    have hsub : (((Finset.range Q).filter (fun v => S0Of v = S0Of v₀)).image S1Of) ⊆ (Finset.univ : Finset CodeS).image reconS := by
      intro S1 hS1; rcases Finset.mem_image.mp hS1 with ⟨v, hv_f, rfl⟩
      have hv := Finset.mem_range.mp (Finset.mem_filter.mp hv_f).1; have hSv := (Finset.mem_filter.mp hv_f).2
      let Tv := (Set.toFinite (S1Of v)).toFinset
      have hTv_le : Tv.card ≤ K₀ := by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), show S1Of v = (fun xy : ℕ × ℕ => τ xy.1) '' P v by ext a; simp [S1Of]]
        exact le_trans (Set.ncard_image_le (hP_fin v hv)) (hP v hv).2
      let eT := Tv.equivFin
      have hpick : ∀ x ∈ Tv, ∃ c : Fin K₀, enum c = x.1 := fun x hx => by
        rcases (Set.toFinite (S1Of v)).mem_toFinset.mp hx with ⟨xy, hxy, heq⟩
        exact henum x.1 ((Set.toFinite (S0Of v₀)).mem_toFinset.mpr (by rw [← hSv]; exact ⟨xy, hxy, congrArg Prod.fst heq⟩))
      let fS : Fin Tv.card → Fin K₀ × Fin H := fun i => (Classical.choose (hpick (eT.symm i).1 (eT.symm i).2), (eT.symm i).1.2)
      refine Finset.mem_image.mpr ⟨⟨⟨Tv.card, by omega⟩, fS⟩, Finset.mem_univ _, Set.ext (fun x => ?_)⟩
      simp only [reconS, Set.mem_ofPred_eq]; constructor
      · rintro ⟨i, hi⟩; dsimp only [fS] at hi; rw [Classical.choose_spec (hpick _ (eT.symm i).2)] at hi
        exact (Set.toFinite (S1Of v)).mem_toFinset.mp ((Prod.ext (congrArg Prod.fst hi) (congrArg Prod.snd hi)) ▸ (eT.symm i).2)
      · intro hx; let i := eT ⟨x, (Set.toFinite (S1Of v)).mem_toFinset.mpr hx⟩
        refine ⟨i, ?_⟩; dsimp only [fS]; rw [Classical.choose_spec (hpick _ (eT.symm i).2), congrArg Subtype.val (eT.symm_apply_apply _)]
    have hcard : Fintype.card CodeS ≤ C_fac := by
      rw [Fintype.card_sigma]
      have ht : ∀ a : Fin (K₀ + 1), Fintype.card (Fin a.val → Fin K₀ × Fin H) ≤ K₀ ^ K₀ * H ^ K₀ := fun a => by
        simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      calc ∑ a : Fin (K₀ + 1), Fintype.card (Fin a.val → Fin K₀ × Fin H)
          ≤ ∑ _ : Fin (K₀ + 1), (K₀ ^ K₀ * H ^ K₀) := Finset.sum_le_sum (fun a _ => ht a)
        _ = (K₀ + 1) * (K₀ ^ K₀ * H ^ K₀) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ C_fac := by
            have h1 : K₀ + 1 ≤ (K₀ + 1) ^ 2 := by nlinarith
            calc (K₀ + 1) * (K₀ ^ K₀ * H ^ K₀) ≤ (K₀ + 1) ^ 2 * (K₀ ^ K₀ * H ^ K₀) := Nat.mul_le_mul_right _ h1
              _ = C_fac := by dsimp only [C_fac]; ring
    calc (((Finset.range Q).filter (fun v => S0Of v = S0Of v₀)).image S1Of).card
        ≤ ((Finset.univ : Finset CodeS).image reconS).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset CodeS).card := Finset.card_image_le
      _ = Fintype.card CodeS := Finset.card_univ
      _ ≤ C_fac := hcard
  exact ⟨hpart1, hpart2, hpart3⟩

end

section
set_option autoImplicit false

/-- Under explicit growth inequalities on Q, constructs a hash h : ℕ → Fin ⌊Q^(δ/(6 C₀))⌋₊ via
bounded-summand Chernoff union bounds such that every hashed label satisfies the per-label weighted
older-set cap. -/
theorem randomHash_exists_weighted_cap :
    ∀ (δ : ℝ), (0 : ℝ) < δ → δ < (1 : ℝ) / (2 : ℝ) → ∀ (C₀ : ℝ), (1 : ℝ) ≤ C₀ →
      ∀ (C_old : ℝ), (1 : ℝ) ≤ C_old → ∀ (Q : ℕ), (3 : ℕ) ≤ Q →
      (2 : ℝ) ≤ Real.rpow (Q : ℝ) (δ / ((6 : ℝ) * C₀)) → (4 : ℝ) * Real.exp (1 : ℝ) * C_old * (Real.log
      (Q : ℝ)) ^ (3 : ℕ) ≤ Real.rpow (Q : ℝ) (δ / ((48 : ℝ) * C₀)) → ∀ (D : Set ℕ),
      ∀ (T₀ : ℕ), (T₀ : ℝ) ≤ Real.rpow (Q : ℝ) (δ / (2 : ℝ)) → ∀ (τ₀ : ℕ → Fin T₀),
      ∀ (r : ℕ), (r : ℝ) ≤ Real.rpow (Q : ℝ) ((2 : ℝ) / (3 : ℝ)) → ∀ (W : Fin r → ℕ →
      ℝ), (∀ (j : Fin r), ∀ (y : ℕ), y < Q → (0 : ℝ) ≤ W j y ∧ W j y ≤ (1 : ℝ)) → (∀ (j : Fin r),
      ∀ (v : ℕ), v < Q → Finset.sum (Finset.range Q) (Set.indicator D (fun (x : ℕ) =>
      W j ((v + Q - x) % Q))) ≤ C_old * (Real.log (Q : ℝ)) ^ (3 : ℕ) * ((1 : ℝ) + Finset.sum
      (Finset.range Q) (W j) / Real.sqrt (Q : ℝ))) → ∃ (h : ℕ →
      Fin (Nat.floor (Real.rpow (Q : ℝ) (δ / ((6 : ℝ) * C₀))))), ∀ (j : Fin r), ∀ (v : ℕ), v < Q →
      ∀ (ℓ₀ : Fin T₀), ∀ (t : Fin (Nat.floor (Real.rpow (Q : ℝ) (δ / ((6 : ℝ) * C₀))))),
      Finset.sum (Finset.range Q) (Set.indicator (Set.ofPred (fun (x : ℕ) => x ∈ D ∧ τ₀ x = ℓ₀ ∧
      h x = t)) (fun (x : ℕ) => W j ((v + Q - x) % Q))) ≤
      ((192 : ℝ) * C₀ / δ) * ((1 : ℝ) + (Real.log (Q : ℝ)) ^ (3 : ℕ) * Finset.sum (Finset.range Q)
      (W j) / Real.rpow (Q : ℝ) ((1 : ℝ) / (2 : ℝ) + δ / ((8 : ℝ) * C₀))) :=
  by
  classical
  intro δ hδ_pos hδ_lt C₀ hC₀ C_old hCold Q hQ_ge3 hQ_rpow1 hQ_log3 D T₀ hT₀ τ₀ r hr W hW hW_old
  let q : ℝ := (Q : ℝ)
  let e6 := δ / (6 * C₀); let e8 := δ / (8 * C₀); let e24 := δ / (24 * C₀); let e48 := δ / (48 * C₀)
  have hq1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 1 ≤ Q)
  have hqp : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < Q)
  have hq_gt1 : 1 < q := by dsimp only [q]; exact_mod_cast (by omega : 1 < Q)
  have hQ_rpow1' : 2 ≤ q ^ e6 := hQ_rpow1
  have hQ_log3' : 4 * Real.exp 1 * C_old * (Real.log q) ^ 3 ≤ q ^ e48 := hQ_log3
  have hT₀' : (T₀ : ℝ) ≤ q ^ (δ / 2) := hT₀
  have hr' : (r : ℝ) ≤ q ^ ((2 : ℝ) / 3) := hr
  have hlogQ_ge1 : 1 ≤ Real.log q := by
    have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hQ_ge3
    have h1 := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ q by linarith [Real.exp_one_lt_d9, hq3])
    rwa [Real.log_exp] at h1
  let C_hash : ℝ := 192 * C₀ / δ
  have hChash_ge1 : 1 ≤ C_hash := by dsimp only [C_hash]; rw [le_div_iff₀ hδ_pos]; linarith
  have hrpn : ∀ e : ℝ, 0 ≤ q ^ e := fun e => Real.rpow_nonneg (le_of_lt hqp) e
  have hCh_nn : 0 ≤ C_hash := le_trans zero_le_one hChash_ge1
  let H : ℕ := Nat.floor (q ^ e6)
  have hH_ge2 : 2 ≤ H := Nat.le_floor hQ_rpow1'
  have hH_ge1 : 1 ≤ H := by omega
  have hH_le : (H : ℝ) ≤ q ^ e6 := Nat.floor_le (hrpn _)
  have hH_half : (1 / 2 : ℝ) * q ^ e6 ≤ (H : ℝ) := by linarith [Nat.lt_floor_add_one (q ^ e6)]
  let idxEquiv := (Fintype.equivFin (Fin r × Fin Q × Fin T₀ × Fin H)).symm
  let L_ev : ℕ := Fintype.card (Fin r × Fin Q × Fin T₀ × Fin H)
  have hL_ev : L_ev = r * Q * T₀ * H := by dsimp only [L_ev]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  let M_wt : Fin r → ℝ := fun j => (Finset.range Q).sum (W j)
  have hM_nn : ∀ j, 0 ≤ M_wt j := fun j => Finset.sum_nonneg (fun y hy => (hW j y (Finset.mem_range.mp hy)).1)
  let A_sc : Fin r → ℝ := fun j => 1 + M_wt j / q ^ ((1 : ℝ) / 2 + e8)
  have hA_ge1 : ∀ j, 1 ≤ A_sc j := fun j => by dsimp only [A_sc]; linarith [div_nonneg (hM_nn j) (hrpn ((1 : ℝ) / 2 + e8))]
  let g_ch : Fin L_ev → Fin Q → Fin H → ℝ := fun ℓ x s =>
    let p := idxEquiv ℓ
    if x.val ∈ D ∧ τ₀ x.val = p.2.2.1 ∧ s = p.2.2.2 then (1 / A_sc p.1) * W p.1 ((p.2.1.val + Q - x.val) % Q) else 0
  let μ_ch : ℝ := 4 * C_old * (Real.log q) ^ 3 / q ^ e24
  have hμ_pos : 0 < μ_ch := by
    have : 0 < Real.log q := lt_of_lt_of_le zero_lt_one hlogQ_ge1
    dsimp only [μ_ch]; positivity
  have hg_bds : ∀ ℓ x s, 0 ≤ g_ch ℓ x s ∧ g_ch ℓ x s ≤ 1 := fun ℓ x s => by
    dsimp only [g_ch]; split_ifs
    · have hWxy := hW (idxEquiv ℓ).1 (((idxEquiv ℓ).2.1.val + Q - x.val) % Q) (Nat.mod_lt _ (by omega))
      have hAp := lt_of_lt_of_le zero_lt_one (hA_ge1 (idxEquiv ℓ).1)
      have h1 : 1 / A_sc (idxEquiv ℓ).1 ≤ 1 := (div_le_one hAp).mpr (hA_ge1 _)
      exact ⟨mul_nonneg (div_nonneg zero_le_one (le_of_lt hAp)) hWxy.1, by nlinarith only [h1, hWxy.1, hWxy.2]⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  have hg_mean : ∀ ℓ : Fin L_ev, ∑ x : Fin Q, (1 / (H : ℝ)) * ∑ s : Fin H, g_ch ℓ x s ≤ μ_ch := by
    intro ℓ
    let j := (idxEquiv ℓ).1; let v := (idxEquiv ℓ).2.1; let ℓ₀ := (idxEquiv ℓ).2.2.1; let t := (idxEquiv ℓ).2.2.2
    have hinner : ∀ x : Fin Q, ∑ s : Fin H, g_ch ℓ x s =
        if x.val ∈ D ∧ τ₀ x.val = ℓ₀ then (1 / A_sc j) * W j ((v.val + Q - x.val) % Q) else 0 := fun x => by
      by_cases hc : x.val ∈ D ∧ τ₀ x.val = ℓ₀
      · rw [Finset.sum_eq_single t]
        · dsimp only [g_ch]; split_ifs with h1
          · rfl
          · exact absurd ⟨hc.1, hc.2, rfl⟩ h1
        · intro s _ hne; dsimp only [g_ch]; split_ifs with h1
          · exact absurd h1.2.2 hne
          · rfl
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · trans (0 : ℝ)
        · apply Finset.sum_eq_zero; intro s _; dsimp only [g_ch]; split_ifs with h1
          · exact absurd ⟨h1.1, h1.2.1⟩ hc
          · rfl
        · split_ifs; rfl
    have hHp : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hAp : 0 < A_sc j := lt_of_lt_of_le zero_lt_one (hA_ge1 j)
    have hsum_le : ∑ x : Fin Q, (1 / (H : ℝ)) * ∑ s : Fin H, g_ch ℓ x s ≤
        (1 / ((H : ℝ) * A_sc j)) * (Finset.range Q).sum (Set.indicator D (fun x => W j ((v.val + Q - x) % Q))) := by
      have h1 : ∑ x : Fin Q, (1 / (H : ℝ)) * ∑ s : Fin H, g_ch ℓ x s ≤
          ∑ x : Fin Q, (1 / ((H : ℝ) * A_sc j)) * Set.indicator D (fun n => W j ((v.val + Q - n) % Q)) x.val := by
        apply Finset.sum_le_sum; intro x _; rw [hinner x]
        by_cases hxD : x.val ∈ D
        · rw [Set.indicator_of_mem hxD]
          by_cases hτ : τ₀ x.val = ℓ₀
          · simp only [hxD, hτ, and_self, ↓reduceIte]; exact le_of_eq (by rw [← mul_assoc, one_div_mul_one_div])
          · have hnp : ¬(x.val ∈ D ∧ τ₀ x.val = ℓ₀) := fun h => hτ h.2
            simp only [hnp, ↓reduceIte, mul_zero]
            exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (le_of_lt hHp) (le_of_lt hAp)))
              (hW j ((v.val + Q - x.val) % Q) (Nat.mod_lt _ (by omega))).1
        · rw [Set.indicator_of_notMem hxD]; have hnp : ¬(x.val ∈ D ∧ τ₀ x.val = ℓ₀) := fun h => hxD h.1
          simp only [hnp, ↓reduceIte, mul_zero, le_refl]
      calc ∑ x : Fin Q, (1 / (H : ℝ)) * ∑ s : Fin H, g_ch ℓ x s
          ≤ ∑ x : Fin Q, (1 / ((H : ℝ) * A_sc j)) * Set.indicator D (fun n => W j ((v.val + Q - n) % Q)) x.val := h1
        _ = (1 / ((H : ℝ) * A_sc j)) * (Finset.range Q).sum (Set.indicator D (fun n => W j ((v.val + Q - n) % Q))) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n => Set.indicator D (fun n => W j ((v.val + Q - n) % Q)) n)]
    have hratio : (1 + M_wt j / Real.sqrt q) / A_sc j ≤ 2 * q ^ e8 := by
      have h1_le : 1 ≤ q ^ e8 := Real.one_le_rpow hq1 (by dsimp only [e8]; positivity)
      have ht1 : 1 / A_sc j ≤ 1 := (div_le_one hAp).mpr (hA_ge1 j)
      have ht2 : (M_wt j / Real.sqrt q) / A_sc j ≤ q ^ e8 := by
        rw [div_le_iff₀ hAp]; dsimp only [A_sc]
        have hmul : q ^ e8 * (M_wt j / q ^ ((1 : ℝ) / 2 + e8)) = M_wt j / Real.sqrt q := by
          rw [Real.sqrt_eq_rpow q, Real.rpow_add hqp, mul_div_assoc', mul_comm (q ^ e8) (M_wt j),
              mul_div_mul_right _ _ (ne_of_gt (Real.rpow_pos_of_pos hqp e8))]
        linarith [hrpn e8, show q ^ e8 * (1 + M_wt j / q ^ ((1 : ℝ) / 2 + e8)) = q ^ e8 + M_wt j / Real.sqrt q by rw [mul_add, mul_one, hmul]]
      rw [add_div]; linarith
    have hinvH : 1 / (H : ℝ) ≤ 2 / q ^ e6 := by rw [div_le_div_iff₀ hHp (Real.rpow_pos_of_pos hqp _)]; linarith
    have hCL_nn : 0 ≤ C_old * (Real.log q) ^ 3 := mul_nonneg (le_trans zero_le_one hCold) (pow_nonneg (le_trans zero_le_one hlogQ_ge1) 3)
    have hnum_nn : 0 ≤ 1 + M_wt j / Real.sqrt q := by linarith [div_nonneg (hM_nn j) (Real.sqrt_nonneg q)]
    have hsub : q ^ e8 / q ^ e6 = 1 / q ^ e24 := by
      rw [div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hqp _)) (ne_of_gt (Real.rpow_pos_of_pos hqp _)), one_mul, ← Real.rpow_add hqp]
      congr 1; dsimp only [e8, e6, e24]; field_simp; ring
    calc ∑ x : Fin Q, (1 / (H : ℝ)) * ∑ s : Fin H, g_ch ℓ x s
        ≤ (1 / ((H : ℝ) * A_sc j)) * (C_old * (Real.log q) ^ 3 * (1 + M_wt j / Real.sqrt q)) :=
          le_trans hsum_le (mul_le_mul_of_nonneg_left (hW_old j v.val v.isLt) (div_nonneg zero_le_one (mul_nonneg (le_of_lt hHp) (le_of_lt hAp))))
      _ = (1 / (H : ℝ)) * (C_old * (Real.log q) ^ 3) * ((1 + M_wt j / Real.sqrt q) / A_sc j) := by rw [← one_div_mul_one_div]; ring
      _ ≤ (2 / q ^ e6) * (C_old * (Real.log q) ^ 3) * (2 * q ^ e8) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinvH hCL_nn) hratio (div_nonneg hnum_nn (le_of_lt hAp)) (mul_nonneg (div_nonneg (by norm_num) (hrpn _)) hCL_nn)
      _ = 4 * C_old * (Real.log q) ^ 3 * (q ^ e8 / q ^ e6) := by ring
      _ = μ_ch := by rw [hsub]; dsimp only [μ_ch]; ring
  have hratio_ch : (Real.exp 1 * μ_ch) / C_hash ≤ q ^ (-e48) := by
    have h1 : Real.exp 1 * μ_ch ≤ q ^ (-e48) := by
      dsimp only [μ_ch]
      rw [show Real.exp 1 * (4 * C_old * (Real.log q) ^ 3 / q ^ e24) = (4 * Real.exp 1 * C_old * (Real.log q) ^ 3) / q ^ e24 by ring]
      calc (4 * Real.exp 1 * C_old * (Real.log q) ^ 3) / q ^ e24 ≤ q ^ e48 / q ^ e24 := div_le_div_of_nonneg_right hQ_log3' (hrpn _)
        _ = q ^ (-e48) := by rw [← Real.rpow_sub hqp]; congr 1; dsimp only [e48, e24]; field_simp; ring
    exact le_trans (div_le_self (mul_nonneg (le_of_lt (Real.exp_pos 1)) (le_of_lt hμ_pos)) hChash_ge1) h1
  have hμ_lt_z : μ_ch < C_hash := by
    have hlt1 : q ^ (-e48) < 1 := by rw [← Real.rpow_zero q]; exact Real.rpow_lt_rpow_of_exponent_lt hq_gt1 (by linarith [show 0 < e48 by dsimp only [e48]; positivity])
    have h2 : Real.exp 1 * μ_ch < C_hash := (div_lt_one (lt_of_lt_of_le zero_lt_one hChash_ge1)).mp (lt_of_le_of_lt hratio_ch hlt1)
    nlinarith only [h2, show (1 : ℝ) < Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)], hμ_pos]
  have hunion_lt1 : (L_ev : ℝ) * (((Real.exp 1 * μ_ch) / C_hash) ^ (C_hash / 1)) < 1 := by
    have hbase_nn : 0 ≤ (Real.exp 1 * μ_ch) / C_hash := div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos 1)) (le_of_lt hμ_pos)) hCh_nn
    have hpow_le : (((Real.exp 1 * μ_ch) / C_hash) ^ (C_hash / 1)) ≤ q ^ (-4 : ℝ) := by
      rw [div_one]; have h1 := Real.rpow_le_rpow hbase_nn hratio_ch hCh_nn; rw [← Real.rpow_mul (le_of_lt hqp)] at h1
      have hexp : -e48 * C_hash = -4 := by dsimp only [e48, C_hash]; field_simp; ring
      rwa [hexp] at h1
    have hLev_le : (L_ev : ℝ) ≤ q ^ (2 : ℝ) := by
      rw [hL_ev]; push_cast
      have hH_le6 : (H : ℝ) ≤ q ^ (δ / 6) := le_trans hH_le (Real.rpow_le_rpow_of_exponent_le hq1
        (by dsimp only [e6]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hδ_pos, hC₀]))
      have hprod : (r : ℝ) * q * (T₀ : ℝ) * (H : ℝ) ≤ q ^ ((2 : ℝ) / 3) * q ^ (1 : ℝ) * q ^ (δ / 2) * q ^ (δ / 6) := by
        rw [Real.rpow_one]
        have h1 := mul_le_mul hr' (le_refl q) (le_of_lt hqp) (hrpn _)
        have h2 := mul_le_mul h1 hT₀' (Nat.cast_nonneg T₀) (mul_nonneg (hrpn _) (le_of_lt hqp))
        exact mul_le_mul h2 hH_le6 (Nat.cast_nonneg H) (mul_nonneg (mul_nonneg (hrpn _) (le_of_lt hqp)) (hrpn _))
      calc (r : ℝ) * q * (T₀ : ℝ) * (H : ℝ) ≤ q ^ ((2 : ℝ) / 3) * q ^ (1 : ℝ) * q ^ (δ / 2) * q ^ (δ / 6) := hprod
        _ = q ^ ((2 : ℝ) / 3 + 1 + δ / 2 + δ / 6) := by rw [← Real.rpow_add hqp, ← Real.rpow_add hqp, ← Real.rpow_add hqp]
        _ ≤ q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    calc (L_ev : ℝ) * (((Real.exp 1 * μ_ch) / C_hash) ^ (C_hash / 1))
        ≤ q ^ (2 : ℝ) * q ^ (-4 : ℝ) := mul_le_mul hLev_le hpow_le (Real.rpow_nonneg hbase_nn _) (hrpn _)
      _ = q ^ (-2 : ℝ) := by rw [← Real.rpow_add hqp]; norm_num
      _ < 1 := by rw [← Real.rpow_zero q]; exact Real.rpow_lt_rpow_of_exponent_lt hq_gt1 (by norm_num)
  rcases uniform_product_exists_small_sum Q H hH_ge1 L_ev 1 zero_lt_one μ_ch hμ_pos C_hash hμ_lt_z g_ch hg_bds hg_mean hunion_lt1 with ⟨ω, hω⟩
  let h : ℕ → Fin H := fun x => if hx : x < Q then ω ⟨x, hx⟩ else ⟨0, by omega⟩
  refine ⟨h, fun j v hv ℓ₀ t => ?_⟩
  let ℓ : Fin L_ev := idxEquiv.symm (j, ⟨v, hv⟩, ℓ₀, t)
  have hℓ_eq : idxEquiv ℓ = (j, ⟨v, hv⟩, ℓ₀, t) := idxEquiv.apply_symm_apply _
  have hsum_eq : (Finset.range Q).sum (Set.indicator (Set.ofPred (fun x => x ∈ D ∧ τ₀ x = ℓ₀ ∧ h x = t)) (fun x => W j ((v + Q - x) % Q))) =
      A_sc j * ∑ x : Fin Q, g_ch ℓ x (ω x) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    dsimp only [g_ch]; rw [hℓ_eq]
    have hx_h : h x.val = ω x := by dsimp only [h]; simp only [x.isLt, ↓reduceDIte]
    by_cases hc : x.val ∈ D ∧ τ₀ x.val = ℓ₀ ∧ ω x = t
    · have hmem : x.val ∈ Set.ofPred (fun y => y ∈ D ∧ τ₀ y = ℓ₀ ∧ h y = t) := by change x.val ∈ D ∧ τ₀ x.val = ℓ₀ ∧ h x.val = t; rw [hx_h]; exact hc
      simp only [hc, and_self, ↓reduceIte, Set.indicator_of_mem hmem]
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one (hA_ge1 j))), one_mul]
    · have hnmem : x.val ∉ Set.ofPred (fun y => y ∈ D ∧ τ₀ y = ℓ₀ ∧ h y = t) := fun hm => by
        apply hc; change x.val ∈ D ∧ τ₀ x.val = ℓ₀ ∧ h x.val = t at hm; rwa [← hx_h]
      simp only [hc, ↓reduceIte, Set.indicator_of_notMem hnmem, mul_zero]
  rw [hsum_eq]
  have hA_le : A_sc j ≤ 1 + (Real.log q) ^ 3 * M_wt j / q ^ ((1 : ℝ) / 2 + e8) := by
    dsimp only [A_sc]; linarith [div_le_div_of_nonneg_right (le_mul_of_one_le_left (hM_nn j) (one_le_pow₀ (n := 3) hlogQ_ge1)) (hrpn ((1 : ℝ) / 2 + e8))]
  calc A_sc j * ∑ x : Fin Q, g_ch ℓ x (ω x)
      ≤ A_sc j * C_hash := mul_le_mul_of_nonneg_left (le_of_lt (hω ℓ)) (le_trans zero_le_one (hA_ge1 j))
    _ = C_hash * A_sc j := mul_comm _ _
    _ ≤ C_hash * (1 + (Real.log q) ^ 3 * M_wt j / q ^ ((1 : ℝ) / 2 + e8)) := mul_le_mul_of_nonneg_left hA_le hCh_nn

end

section
set_option autoImplicit false

/-- Assembles the 48-digit class-buffered twisted filler-lift block, AP prime selection with
periodic lifting and weighted older-set folding, and the general random-hash label refinement lemma.
-/
theorem classBuffered48_periodicLift_and_hashRefinement :
    (∀ (p : ℕ), Nat.Prime p → ∀ (f : ℕ), (2 : ℕ) ≤ f → ∀ (m : Fin 16 →
      ℕ), (∀ (i : Fin 16), (2 : ℕ) ≤ m i) → ∀ (F : ∀ (i : Fin 16), Fin (m i) →
      Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), ∀ (s₁ : Fin (m i)), ∀ (s₂ : Fin (m i)), s₁ ≠ s₂ →
      ∀ (q₀ : Prod (ZMod p) (ZMod p)), ¬ (q₀ ∈ F i s₁ ∧ q₀ ∈ F i s₂)) → ∀ (L : Fin 16 → ℝ),
      ∀ (U_b : Fin 16 → ℝ), (∀ (i : Fin 16), (0 : ℝ) ≤ L i ∧ (∀ (a : ZMod p), ∀ (b₀ : ZMod p),
      ∀ (h : ZMod (m i)), L i ≤ ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ F i (Prod.fst st) ∧ Prod.snd r ∈ F i (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ∧
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ F i (Prod.fst st) ∧ Prod.snd r ∈ F i (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ U_b i)) → ∀ (U : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → (Fin 16 → Prod (ZMod p) (ZMod p))), Function.Bijective U →
      (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 →
      Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (t : Fin 16),
      Fin.val t < Fin.val i → x t = y t) → f_tr i x = f_tr i y) →
      ∀ (q_vec : ℕ), q_vec = (p * f) ^ (32 : ℕ) → ∀ (q_cls : ℕ), q_cls =
      Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) →
      ∀ (q : ℕ), q = q_vec * q_cls → ∀ (P_cls : Fin 16 → ℕ), (∀ (i : Fin 16), P_cls i =
      Finset.prod (Finset.filter (fun (t : Fin 16) => Fin.val t < Fin.val i) (Finset.univ : Finset
      (Fin 16))) (fun (t : Fin 16) => m t * f)) → ∀ (u_dec : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (x : ℕ), ∀ (i : Fin 16), u_dec x i =
      Prod.mk (((x / (p * f) ^ ((2 : ℕ) * Fin.val i)) % p : ℕ) : ZMod p) (((x / (p * f) ^
      ((2 : ℕ) * Fin.val i + (1 : ℕ))) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (x : ℕ),
      ∀ (r : Fin 32), j_vec x r = ((x / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (j_cls : ℕ → Fin 16 →
      ℕ), (∀ (x : ℕ), ∀ (i : Fin 16), j_cls x i = ((x / (q_vec * P_cls i)) % (m i * f)) / (m i)) →
      ∀ (D₀ : Set ℕ), (∀ (x : ℕ), x ∈ D₀ ↔ x < q ∧ (∃ (σ : ∀ (i : Fin 16), Fin (m i)), (∀ (i : Fin 16),
      Fin.val (σ i) = (x / (q_vec * P_cls i)) % (m i)) ∧ (∀ (i : Fin 16),
      (U (u_dec x)) i - f_tr i (U (u_dec x)) ∈ F i (σ i)))) →
      Set.ncard D₀ = f ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      Finset.sum (Finset.univ : Finset (Fin (m i))) (fun (s : Fin (m i)) => Set.ncard (F i s))) ∧
      (∀ (v : ℕ), v < q → ((f - (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset
      (Fin 16)) L ≤ (cycConv q D₀ D₀ v : ℝ) ∧ (cycConv q D₀ D₀ v : ℝ) ≤
      ((f + (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) U_b) ∧
      (∀ (v : ℕ), v < q → ∀ (x₀ : ℕ), x₀ < q → ∀ (y₀ : ℕ), y₀ < q → ∀ (η : ℕ), η ≤ (1 : ℕ) →
      x₀ + y₀ = v + η * q → (∀ (r : Fin 32), (j_vec x₀ r < j_vec v r →
      (x₀ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₀ % (p * f) ^ (Fin.val r + (1 : ℕ))) / (p * f) ^
      (Fin.val r + (1 : ℕ)) = (0 : ℕ)) ∧ (j_vec v r < j_vec x₀ r →
      (x₀ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₀ % (p * f) ^ (Fin.val r + (1 : ℕ))) / (p * f) ^
      (Fin.val r + (1 : ℕ)) = (1 : ℕ))) ∧ (∀ (i : Fin 16), (j_cls x₀ i < j_cls v i →
      (x₀ % (q_vec * (P_cls i * (m i * f))) + y₀ % (q_vec * (P_cls i * (m i * f)))) / (q_vec *
      (P_cls i * (m i * f))) = (0 : ℕ)) ∧ (j_cls v i < j_cls x₀ i →
      (x₀ % (q_vec * (P_cls i * (m i * f))) + y₀ % (q_vec * (P_cls i * (m i * f)))) / (q_vec *
      (P_cls i * (m i * f))) = (1 : ℕ)))) ∧ (∀ (v : ℕ), v < q → ∀ (x₁ : ℕ), x₁ < q →
      ∀ (y₁ : ℕ), y₁ < q → ∀ (η₁ : ℕ), η₁ ≤ (1 : ℕ) → ∀ (x₂ : ℕ), x₂ < q → ∀ (y₂ : ℕ), y₂ < q →
      ∀ (η₂ : ℕ), η₂ ≤ (1 : ℕ) → x₁ + y₁ = v + η₁ * q → x₂ + y₂ = v + η₂ * q →
      (∀ (r : Fin 32), j_vec x₁ r = j_vec x₂ r ∧ j_vec x₁ r ≠ j_vec v r) →
      (∀ (i : Fin 16), j_cls x₁ i = j_cls x₂ i ∧ j_cls x₁ i ≠ j_cls v i) → η₁ = η₂ ∧
      (∀ (r : Fin 32), (x₁ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₁ % (p * f) ^ (Fin.val r + (1 : ℕ))) /
      (p * f) ^ (Fin.val r + (1 : ℕ)) = (x₂ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₂ % (p * f) ^
      (Fin.val r + (1 : ℕ))) / (p * f) ^ (Fin.val r + (1 : ℕ))) ∧
      (∀ (i : Fin 16), (x₁ % (q_vec * (P_cls i * (m i * f))) + y₁ % (q_vec * (P_cls i * (m i * f)))) /
      (q_vec * (P_cls i * (m i * f))) = (x₂ % (q_vec * (P_cls i * (m i * f))) + y₂ % (q_vec * (P_cls i *
      (m i * f)))) / (q_vec * (P_cls i * (m i * f)))) ∧ u_dec x₁ + u_dec y₁ = u_dec x₂ + u_dec y₂ ∧
      (∀ (i : Fin 16), (((x₁ / (q_vec * P_cls i)) % (m i) + (y₁ / (q_vec * P_cls i)) % (m i) : ℕ) : ZMod
      (m i)) = (((x₂ / (q_vec * P_cls i)) % (m i) + (y₂ / (q_vec * P_cls i)) % (m i) : ℕ) : ZMod
      (m i)))) ∧ (∀ (v : ℕ), v < q → (cycPairConv q (fun (xy : Prod ℕ ℕ) =>
      indicatorOne D₀ (Prod.fst xy) * indicatorOne D₀ (Prod.snd xy) * Set.indicator (Set.ofPred (fun
      (ab : Prod ℕ ℕ) => (∃ (r : Fin 32), j_vec (Prod.fst ab) r = j_vec v r) ∨
      (∃ (i : Fin 16), j_cls (Prod.fst ab) i = j_cls v i))) (Function.const (Prod ℕ ℕ)
      (1 : ℕ)) xy) v : ℝ) ≤ (96 : ℝ) * ((f + (1 : ℕ) : ℕ) : ℝ) ^ (47 : ℕ) * Finset.prod
      (Finset.univ : Finset (Fin 16)) U_b)) ∧ (∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), (2 : ℕ) ≤ m i) →
      ∀ (L : Fin 16 → ℝ), ∀ (U_b : Fin 16 → ℝ), (∀ (i : Fin 16), (0 : ℝ) ≤ L i) →
      ∀ (f : ℕ), (2 : ℕ) ≤ f → ∀ (K_min : ℕ), (4 : ℕ) ≤ K_min → ∀ (P_min : ℕ), ∀ (a₀ : ℕ),
      ∀ (M₀ : ℕ), (1 : ℕ) ≤ M₀ → ∀ (C_m : ℝ), (1 : ℝ) < C_m → ∀ (N_m : ℕ), (∀ (N : ℕ), N_m ≤ N →
      ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ N < p ∧ (p : ℝ) ≤ C_m * (N : ℝ)) → ∃ (Q₀ : ℕ),
      ∃ (C_den : ℝ), ∃ (C_old : ℝ), (1 : ℝ) ≤ C_den ∧ (1 : ℝ) ≤ C_old ∧ ∀ (Q : ℕ), Q₀ ≤ Q →
      ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ P_min ≤ p ∧ (∀ (i : Fin 16), m i ≤ p) ∧
      ∀ (q_vec : ℕ), q_vec = (p * f) ^ (32 : ℕ) → ∀ (q_cls : ℕ), q_cls =
      Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) →
      ∀ (q : ℕ), q = q_vec * q_cls → K_min ≤ Q / q ∧ ((Q / q : ℕ) : ℝ) < (2 : ℝ) * C_m ^ (32 : ℕ) *
      (K_min : ℝ) ∧ ∀ (F : ∀ (i : Fin 16), Fin (m i) → Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16),
      ∀ (s : Fin (m i)), p ≤ Set.ncard (F i s) ∧ Set.ncard (F i s) ≤ (2 : ℕ) * p) → (∀ (i : Fin 16),
      ∀ (s₁ : Fin (m i)), ∀ (s₂ : Fin (m i)), s₁ ≠ s₂ → ∀ (q₀ : Prod (ZMod p) (ZMod p)),
      ¬ (q₀ ∈ F i s₁ ∧ q₀ ∈ F i s₂)) → (∀ (i : Fin 16), ∀ (α : ZMod p), ∀ (β : ZMod p),
      ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p)) →
      Set.ncard (Set.ofPred (fun (q₀ : Prod (ZMod p) (ZMod p)) => α * Prod.fst q₀ + β * Prod.snd q₀ =
      γ ∧ (∃ (s : Fin (m i)), q₀ ∈ F i s))) ≤ m i * (m i + (1 : ℕ))) → (∀ (i : Fin 16), ∀ (a : ZMod p),
      ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)), L i ≤ ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i))
      (Fin (m i))) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ F i (Prod.fst st) ∧ Prod.snd r ∈ F i (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ∧
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ F i (Prod.fst st) ∧ Prod.snd r ∈ F i (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ U_b i) →
      ∀ (r : ℕ), (r : ℝ) ≤ (Real.log (Q : ℝ)) ^ (5 : ℕ) → ∀ (W : Fin r → ℕ → ℝ), (∀ (j : Fin r),
      ∀ (y : ℕ), y < Q → (0 : ℝ) ≤ W j y ∧ W j y ≤ (1 : ℝ)) →
      ∃ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), ∃ (f_tr : Fin 16 → (Fin 16 → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (t : Fin 16), Fin.val t < Fin.val i → x t = y t) →
      f_tr i x = f_tr i y) ∧ ∀ (P_cls : Fin 16 → ℕ), (∀ (i : Fin 16), P_cls i =
      Finset.prod (Finset.filter (fun (t : Fin 16) => Fin.val t < Fin.val i) (Finset.univ : Finset
      (Fin 16))) (fun (t : Fin 16) => m t * f)) → ∀ (u_dec : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (x : ℕ), ∀ (i : Fin 16), u_dec x i =
      Prod.mk (((x / (p * f) ^ ((2 : ℕ) * Fin.val i)) % p : ℕ) : ZMod p) (((x / (p * f) ^
      ((2 : ℕ) * Fin.val i + (1 : ℕ))) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (x : ℕ),
      ∀ (r₀ : Fin 32), j_vec x r₀ = ((x / (p * f) ^ (Fin.val r₀)) % (p * f)) / p) → ∀ (j_cls : ℕ →
      Fin 16 → ℕ), (∀ (x : ℕ), ∀ (i : Fin 16), j_cls x i =
      ((x / (q_vec * P_cls i)) % (m i * f)) / (m i)) → ∀ (D₀ : Set ℕ), (∀ (x : ℕ), x ∈ D₀ ↔ x < q ∧
      (∃ (σ : ∀ (i : Fin 16), Fin (m i)), (∀ (i : Fin 16), Fin.val (σ i) =
      (x / (q_vec * P_cls i)) % (m i)) ∧ (∀ (i : Fin 16),
      (U (u_dec x)) i - f_tr i (U (u_dec x)) ∈ F i (σ i)))) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧
      x % q ∈ D₀) → (Q / q) * Set.ncard D₀ ≤ Set.ncard D ∧
      Set.ncard D ≤ (Q / q + (1 : ℕ)) * Set.ncard D₀ ∧ (1 : ℝ) ≤
      ((Set.ncard D : ℝ) ^ (2 : ℕ)) / (Q : ℝ) ∧ ((Set.ncard D : ℝ) ^ (2 : ℕ)) / (Q : ℝ) ≤ C_den ∧
      (∀ (v : ℕ), v < Q → ((Q / q - (1 : ℕ) : ℕ) : ℝ) * ((f - (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod
      (Finset.univ : Finset (Fin 16)) L ≤ (cycConv Q D D v : ℝ) ∧
      (cycConv Q D D v : ℝ) ≤ ((Q / q + (2 : ℕ) : ℕ) : ℝ) * ((f + (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) *
      Finset.prod (Finset.univ : Finset (Fin 16)) U_b) ∧ (∀ (v : ℕ), v < Q → ∀ (x : ℕ), x < Q →
      ∀ (y : ℕ), y < Q → ∀ (e : ℕ), e ≤ (1 : ℕ) → x + y = v + e * Q → (x / q < v / q → e = (0 : ℕ)) ∧
      (v / q < x / q → e = (1 : ℕ))) ∧ (∀ (v : ℕ), v < Q →
      (cycPairConv Q (fun (xy : Prod ℕ ℕ) => indicatorOne D (Prod.fst xy) * indicatorOne D
      (Prod.snd xy) * Set.indicator (Set.ofPred (fun (ab : Prod ℕ ℕ) => Prod.fst ab / q =
      v / q)) (Function.const (Prod ℕ ℕ) (1 : ℕ)) xy) v : ℝ) ≤
      (2 : ℝ) * ((f + (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) U_b ∧
      (((f + (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) U_b ≤
      ((6 : ℝ) / (5 : ℝ)) * (f : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun
      (i : Fin 16) => (m i : ℝ)) → (cycPairConv Q (fun (xy : Prod ℕ ℕ) =>
      indicatorOne D (Prod.fst xy) * indicatorOne D (Prod.snd xy) * Set.indicator (Set.ofPred (fun
      (ab : Prod ℕ ℕ) => Prod.fst ab / q = v / q)) (Function.const (Prod ℕ ℕ) (1 : ℕ)) xy) v : ℝ) ≤
      ((3 : ℝ) / (K_min : ℝ)) * (((Set.ncard D : ℝ) ^ (2 : ℕ)) / (Q : ℝ)))) ∧ (∀ (v : ℕ), v < Q →
      (cycPairConv Q (fun (xy : Prod ℕ ℕ) => indicatorOne D (Prod.fst xy) * indicatorOne D
      (Prod.snd xy) * Set.indicator (Set.ofPred (fun (ab : Prod ℕ ℕ) => (Prod.fst ab / q < v / q ∧
      ((∃ (r₀ : Fin 32), j_vec (Prod.fst ab % q) r₀ = j_vec (v % q) r₀) ∨
      (∃ (i : Fin 16), j_cls (Prod.fst ab % q) i = j_cls (v % q) i))) ∨ (v / q < Prod.fst ab / q ∧
      ((∃ (r₀ : Fin 32), j_vec (Prod.fst ab % q) r₀ = j_vec ((v + Q) % q) r₀) ∨
      (∃ (i : Fin 16), j_cls (Prod.fst ab % q) i = j_cls ((v + Q) % q) i))))) (Function.const (Prod ℕ ℕ)
      (1 : ℕ)) xy) v : ℝ) ≤ ((Q / q : ℕ) : ℝ) * (96 : ℝ) * ((f + (1 : ℕ) : ℕ) : ℝ) ^ (47 : ℕ) *
      Finset.prod (Finset.univ : Finset (Fin 16)) U_b ∧ (((f + (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) *
      Finset.prod (Finset.univ : Finset (Fin 16)) U_b ≤ ((6 : ℝ) / (5 : ℝ)) * (f : ℝ) ^ (48 : ℕ) *
      Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => (m i : ℝ)) →
      (cycPairConv Q (fun (xy : Prod ℕ ℕ) => indicatorOne D (Prod.fst xy) * indicatorOne D
      (Prod.snd xy) * Set.indicator (Set.ofPred (fun (ab : Prod ℕ ℕ) => (Prod.fst ab / q < v / q ∧
      ((∃ (r₀ : Fin 32), j_vec (Prod.fst ab % q) r₀ = j_vec (v % q) r₀) ∨
      (∃ (i : Fin 16), j_cls (Prod.fst ab % q) i = j_cls (v % q) i))) ∨ (v / q < Prod.fst ab / q ∧
      ((∃ (r₀ : Fin 32), j_vec (Prod.fst ab % q) r₀ = j_vec ((v + Q) % q) r₀) ∨
      (∃ (i : Fin 16), j_cls (Prod.fst ab % q) i = j_cls ((v + Q) % q) i))))) (Function.const (Prod ℕ ℕ)
      (1 : ℕ)) xy) v : ℝ) ≤ ((144 : ℝ) / ((f + (1 : ℕ) : ℕ) : ℝ)) * (((Set.ncard D : ℝ) ^ (2 : ℕ)) /
      (Q : ℝ)))) ∧ (∀ (j : Fin r), ∀ (v : ℕ), v < Q → Finset.sum (Finset.range Q) (Set.indicator D (fun
      (x : ℕ) => W j ((v + Q - x) % Q))) ≤ C_old * (Real.log (Q : ℝ)) ^ (3 : ℕ) * ((1 : ℝ) + (Finset.sum
      (Finset.range Q) (W j)) / Real.sqrt (Q : ℝ)))) ∧ (∀ (δ : ℝ), (0 : ℝ) < δ → δ < (1 : ℝ) / (2 : ℝ) →
      ∀ (C₀ : ℝ), (1 : ℝ) ≤ C₀ → ∀ (C_old : ℝ), (1 : ℝ) ≤ C_old → ∃ (Q₁ : ℕ),
      ∃ (C_hash : ℝ), (1 : ℝ) ≤ C_hash ∧ ∀ (Q : ℕ), Q₁ ≤ Q → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D → x < Q) →
      (∀ (v : ℕ), v < Q → (cycConv Q D D v : ℝ) ≤ (2 : ℝ) * C₀) →
      ∀ (T₀ : ℕ), (T₀ : ℝ) ≤ Real.rpow (Q : ℝ) (δ / (2 : ℝ)) → ∀ (τ₀ : ℕ → Fin T₀),
      ∀ (r : ℕ), (r : ℝ) ≤ (Real.log (Q : ℝ)) ^ (5 : ℕ) → ∀ (W : Fin r → ℕ → ℝ), (∀ (j : Fin r),
      ∀ (y : ℕ), y < Q → (0 : ℝ) ≤ W j y ∧ W j y ≤ (1 : ℝ)) → (∀ (j : Fin r), ∀ (v : ℕ), v < Q →
      Finset.sum (Finset.range Q) (Set.indicator D (fun (x : ℕ) => W j ((v + Q - x) % Q))) ≤
      C_old * (Real.log (Q : ℝ)) ^ (3 : ℕ) * ((1 : ℝ) + (Finset.sum (Finset.range Q) (W j)) / Real.sqrt
      (Q : ℝ))) → ∃ (H : ℕ), (1 : ℕ) ≤ H ∧ (H : ℝ) ≤ Real.rpow (Q : ℝ) (δ / ((6 : ℝ) * C₀)) ∧
      Real.rpow (Q : ℝ) (δ / ((6 : ℝ) * C₀)) - (1 : ℝ) < (H : ℝ) ∧ ∃ (h : ℕ →
      Fin H), ((T₀ * H : ℕ) : ℝ) ≤ Real.rpow (Q : ℝ) δ ∧ (∀ (P : ℕ →
      Set (Prod ℕ ℕ)), (∀ (v : ℕ), v < Q → ∀ (xy : Prod ℕ ℕ), xy ∈ P v → Prod.fst xy ∈ D ∧
      Prod.snd xy ∈ D ∧ (Prod.fst xy + Prod.snd xy) % Q = v ∧
      Prod.mk (Prod.snd xy) (Prod.fst xy) ∈ P v) → ((Set.ncard (Set.ofPred (fun (L0 : Set (Prod (Fin T₀)
      (Fin T₀))) => ∃ (v : ℕ), v < Q ∧ ∀ (ab : Prod (Fin T₀) (Fin T₀)), ab ∈ L0 ↔
      ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧ τ₀ (Prod.fst xy) = Prod.fst ab ∧
      τ₀ (Prod.snd xy) = Prod.snd ab)) : ℝ) ≤ Real.rpow (Q : ℝ) (δ / (2 : ℝ)) →
      (Set.ncard (Set.ofPred (fun (M1 : Prod (Fin T₀) (Fin H) → Prod (Fin T₀) (Fin H) →
      ℕ) => ∃ (v : ℕ), v < Q ∧ ∀ (ℓ₁ : Prod (Fin T₀) (Fin H)),
      ∀ (ℓ₂ : Prod (Fin T₀) (Fin H)), M1 ℓ₁ ℓ₂ = Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) =>
      xy ∈ P v ∧ Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = ℓ₁ ∧
      Prod.mk (τ₀ (Prod.snd xy)) (h (Prod.snd xy)) = ℓ₂)))) : ℝ) ≤ Real.rpow (Q : ℝ) δ ∧
      (Set.ncard (Set.ofPred (fun (L1 : Set (Prod (Prod (Fin T₀) (Fin H)) (Prod (Fin T₀) (Fin H)))) =>
      ∃ (v : ℕ), v < Q ∧ ∀ (ab : Prod (Prod (Fin T₀) (Fin H)) (Prod (Fin T₀) (Fin H))), ab ∈ L1 ↔
      ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧ Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = Prod.fst ab ∧
      Prod.mk (τ₀ (Prod.snd xy)) (h (Prod.snd xy)) = Prod.snd ab)) : ℝ) ≤ Real.rpow (Q : ℝ) δ) ∧
      ((Set.ncard (Set.ofPred (fun (S0 : Set (Fin T₀)) => ∃ (v : ℕ), v < Q ∧ ∀ (a : Fin T₀), a ∈ S0 ↔
      ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧ τ₀ (Prod.fst xy) = a)) : ℝ) ≤ Real.rpow (Q : ℝ) (δ / (2 : ℝ)) →
      (Set.ncard (Set.ofPred (fun (S1 : Set (Prod (Fin T₀) (Fin H))) => ∃ (v : ℕ), v < Q ∧
      ∀ (a : Prod (Fin T₀) (Fin H)), a ∈ S1 ↔ ∃ (xy : Prod ℕ ℕ), xy ∈ P v ∧
      Prod.mk (τ₀ (Prod.fst xy)) (h (Prod.fst xy)) = a)) : ℝ) ≤ Real.rpow (Q : ℝ) δ)) ∧
      (∀ (v : ℕ), v < Q → (∀ (ℓ₀ : Fin T₀), ∀ (t : Fin H), Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) =>
      Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧ (Prod.fst xy + Prod.snd xy) % Q = v ∧ τ₀ (Prod.fst xy) = ℓ₀ ∧
      h (Prod.fst xy) = t)) ≤ Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) => Prod.fst xy ∈ D ∧
      Prod.snd xy ∈ D ∧ (Prod.fst xy + Prod.snd xy) % Q = v ∧ τ₀ (Prod.fst xy) = ℓ₀))) ∧
      Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) => Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧
      (Prod.fst xy + Prod.snd xy) % Q = v ∧ τ₀ (Prod.fst xy) = τ₀ (Prod.snd xy) ∧
      h (Prod.fst xy) = h (Prod.snd xy))) ≤ Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) =>
      Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧ (Prod.fst xy + Prod.snd xy) % Q = v ∧
      τ₀ (Prod.fst xy) = τ₀ (Prod.snd xy)))) ∧ (∀ (j : Fin r), ∀ (v : ℕ), v < Q → ∀ (ℓ₀ : Fin T₀),
      ∀ (t : Fin H), Finset.sum (Finset.range Q) (Set.indicator (Set.ofPred (fun (x : ℕ) => x ∈ D ∧
      τ₀ x = ℓ₀ ∧ h x = t)) (fun (x : ℕ) => W j ((v + Q - x) % Q))) ≤
      C_hash * ((1 : ℝ) + (Real.log (Q : ℝ)) ^ (3 : ℕ) * (Finset.sum (Finset.range Q) (W j)) / Real.rpow
      (Q : ℝ) ((1 : ℝ) / (2 : ℝ) + δ / ((8 : ℝ) * C₀))))) :=
  by
  refine ⟨classBufferedBlock48_props, ?_, ?_⟩
  · classical
    intro m hm L U_b hL f hf K_min hKmin P_min a₀ M₀ hM₀ C_m hCm N_m hAP
    let q_cls0 := ∏ i : Fin 16, m i * f; let M_const := f ^ 32 * q_cls0
    have hMconst_eq : M_const = f ^ 48 * ∏ i : Fin 16, m i := by
      dsimp only [M_const, q_cls0]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    have hMconst_pos : 1 ≤ M_const := by
      rw [hMconst_eq]; exact Nat.mul_pos (Nat.one_le_pow 48 f (by omega)) (Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => by have := hm i; omega)))
    let K_hi : ℝ := 2 * C_m ^ 32 * (K_min : ℝ)
    have hCm_pos : (0 : ℝ) < C_m := by linarith
    have hKmin_pos : (0 : ℝ) < (K_min : ℝ) := by exact_mod_cast (by omega : 0 < K_min)
    have hKhi_pos : 0 < K_hi := by positivity
    let cap_size := Finset.univ.sup (fun i : Fin 16 => 2 * m i)
    let cap_line := Finset.univ.sup (fun i : Fin 16 => m i * (m i + 1))
    let C_proj : ℝ := max (max 1 ((K_hi + 2) * (M_const : ℝ))) (max (cap_size : ℝ) (cap_line : ℝ))
    have hCproj_ge1 : 1 ≤ C_proj := le_trans (le_max_left _ _) (le_max_left _ _)
    rcases weighted_projection_prefix_translation C_proj hCproj_ge1 with ⟨p₀, C', hC'_pos, hproj⟩
    rcases ap_prime_select_48block m hm f hf K_min hKmin P_min p₀ a₀ M₀ hM₀ C_m hCm N_m hAP with ⟨Q₀, hQ₀_ge3, hselect⟩
    let sqK := Real.sqrt ((K_hi + 2) * (M_const : ℝ))
    let C_den : ℝ := max 1 (2 * (K_hi + 2) * (2 : ℝ) ^ 32 * (M_const : ℝ))
    let C_old : ℝ := max 1 ((2 : ℝ) ^ 32 * C' * sqK)
    refine ⟨Q₀, C_den, C_old, le_max_left _ _, le_max_left _ _, fun Q hQ => ?_⟩
    have hQp : 0 < Q := by have := le_trans hQ₀_ge3 hQ; omega
    rcases hselect Q hQ with ⟨p, hp_prime, hp_mod, hp_Pmin, hp_p₀, hp_m, hq_props⟩
    refine ⟨p, hp_prime, hp_mod, hp_Pmin, hp_m, fun q_vec hq_vec q_cls hq_cls q hq => ?_⟩
    rcases hq_props q_vec hq_vec q_cls hq_cls q hq with ⟨hK_ge, hK_lt, hlog5_le, hlogp_nn, hlogp_le, hQ_le_p32⟩
    refine ⟨hK_ge, hK_lt, fun F hF_card hF_disj hF_line hF_flat r hr W hW => ?_⟩
    have hq_cls_eq : q_cls = q_cls0 := hq_cls
    have hq_eq_nat : q = M_const * p ^ 32 := by rw [hq, hq_vec, hq_cls_eq, mul_pow]; dsimp only [M_const]; ring
    have hq_pos : 0 < q := by rw [hq_eq_nat]; have := hp_prime.pos; positivity
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    let V := Fin 16 → ZMod p × ZMod p; let F_all : Fin 16 → Set (ZMod p × ZMod p) := fun i => Set.ofPred (fun q₀ => ∃ s, q₀ ∈ F i s)
    have hFall_card : ∀ i, (Set.ncard (F_all i) : ℝ) ≤ C_proj * (p : ℝ) := fun i => by
      have hnc : Set.ncard (F_all i) ≤ 2 * m i * p := by
        have hfinU := Set.toFinite (F_all i)
        rw [Set.ncard_eq_toFinset_card _ hfinU]
        calc hfinU.toFinset.card ≤ (Finset.univ.biUnion (fun s => (Set.toFinite (F i s)).toFinset)).card :=
              Finset.card_le_card (fun q₀ hq₀ => by rcases (hfinU.mem_toFinset).mp hq₀ with ⟨s, hs⟩; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, (Set.toFinite _).mem_toFinset.mpr hs⟩)
          _ ≤ ∑ s, (Set.toFinite (F i s)).toFinset.card := Finset.card_biUnion_le
          _ = ∑ s, Set.ncard (F i s) := Finset.sum_congr rfl (fun s _ => (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm)
          _ ≤ ∑ _ : Fin (m i), 2 * p := Finset.sum_le_sum (fun s _ => (hF_card i s).2)
          _ = 2 * m i * p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hcap : ((2 * m i : ℕ) : ℝ) ≤ C_proj :=
        le_trans (Nat.cast_le.mpr (Finset.le_sup (f := fun j => 2 * m j) (Finset.mem_univ i))) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans (Nat.cast_le.mpr hnc) (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hcap (le_of_lt hp_rpos))
    have hFall_line : ∀ i α β γ, (α ≠ 0 ∨ β ≠ 0) → (Set.ncard (Set.ofPred (fun q₀ : ZMod p × ZMod p => α * q₀.1 + β * q₀.2 = γ ∧ q₀ ∈ F_all i)) : ℝ) ≤ C_proj :=
      fun i α β γ hnz => le_trans (Nat.cast_le.mpr (hF_line i α β γ hnz))
        (le_trans (Nat.cast_le.mpr (Finset.le_sup (f := fun j => m j * (m j + 1)) (Finset.mem_univ i))) (le_trans (le_max_right _ _) (le_max_right _ _)))
    let u_dec₀ : ℕ → V := fun x i => ((((x / (p * f) ^ (2 * i.val)) % p : ℕ) : ZMod p), (((x / (p * f) ^ (2 * i.val + 1)) % p : ℕ) : ZMod p))
    let W_tilde : Fin r → V → ℝ := fun j z => ((Finset.range Q).filter (fun y => u_dec₀ y = z)).sum (W j)
    let SJ : Fin r → ℝ := fun j => (Finset.range Q).sum (W j)
    have hSJ_nn : ∀ j, 0 ≤ SJ j := fun j => Finset.sum_nonneg (fun y hy => (hW j y (Finset.mem_range.mp hy)).1)
    let α_norm : Fin r → ℝ := fun j => 1 + SJ j / (p : ℝ) ^ 16
    have hα_ge1 : ∀ j, 1 ≤ α_norm j := fun j => by dsimp only [α_norm]; linarith [div_nonneg (hSJ_nn j) (pow_nonneg (le_of_lt hp_rpos) 16)]
    let W_hat : Fin r → V → ℝ := fun j z => W_tilde j z / α_norm j
    have hfold_j : ∀ j, (∀ z, 0 ≤ W_tilde j z ∧ W_tilde j z ≤ (((Q / q + 1) * f ^ 32 * q_cls : ℕ) : ℝ)) ∧ finsum (W_tilde j) = SJ j := fun j => by
      have hf' := periodicLift48_fold_weight_bound p hp_prime f hf m hm q_vec hq_vec q_cls hq_cls q hq Q hQp u_dec₀ (fun _ _ => rfl) (W j) (hW j) (W_tilde j) (fun _ => rfl)
      exact ⟨hf'.1, hf'.2.1⟩
    have hWhat_ok : ∀ j, (∀ z, 0 ≤ W_hat j z ∧ W_hat j z ≤ C_proj) ∧ finsum (W_hat j) ≤ C_proj * (p : ℝ) ^ 16 := fun j => by
      have hαp := lt_of_lt_of_le zero_lt_one (hα_ge1 j)
      refine ⟨fun z => ⟨div_nonneg ((hfold_j j).1 z).1 (le_of_lt hαp), le_trans (div_le_self ((hfold_j j).1 z).1 (hα_ge1 j)) (le_trans ((hfold_j j).1 z).2 ?_)⟩, ?_⟩
      · rw [show (((Q / q + 1) * f ^ 32 * q_cls : ℕ) : ℝ) = (((Q / q : ℕ) : ℝ) + 1) * (M_const : ℝ) by rw [hq_cls_eq]; dsimp only [M_const]; push_cast; ring]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M_const)) (le_trans (le_max_right _ _) (le_max_left _ _))
      · rw [show finsum (W_hat j) = finsum (W_tilde j) / α_norm j by rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_div], (hfold_j j).2]
        have hle : SJ j / α_norm j ≤ (p : ℝ) ^ 16 := by
          rw [div_le_iff₀ hαp]; dsimp only [α_norm]
          linarith [show (p : ℝ) ^ 16 * (1 + SJ j / (p : ℝ) ^ 16) = (p : ℝ) ^ 16 + SJ j by field_simp, pow_pos hp_rpos 16]
        exact le_trans hle (le_mul_of_one_le_left (le_of_lt (pow_pos hp_rpos 16)) hCproj_ge1)
    rcases hproj p hp_prime hp_p₀ F_all hFall_card hFall_line r (le_trans hr hlog5_le) W_hat hWhat_ok with ⟨U, f_peel, hf_peel⟩
    let f_tr : Fin 16 → V → ZMod p × ZMod p := fun i x => f_peel i (fun t => x ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩)
    have hf_tr_pref : ∀ i x y, (∀ t : Fin 16, t.val < i.val → x t = y t) → f_tr i x = f_tr i y :=
      fun i x y hxy => congrArg (f_peel i) (funext (fun t => hxy ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩ t.isLt))
    refine ⟨U, f_tr, hf_tr_pref, fun P_cls hP_cls u_dec hu_dec j_vec hj_vec j_cls hj_cls D₀ hD₀ D hD => ?_⟩
    have hu_eq : u_dec = u_dec₀ := funext (fun x => funext (fun i => hu_dec x i))
    have hblk := classBufferedBlock48_props p hp_prime f hf m hm F hF_disj L U_b (fun i => ⟨hL i, hF_flat i⟩)
      (fun v => U v) U.bijective (fun v₁ v₂ => U.map_add v₁ v₂) f_tr hf_tr_pref q_vec hq_vec q_cls hq_cls q hq P_cls hP_cls u_dec hu_dec j_vec hj_vec j_cls hj_cls D₀ hD₀
    have hD₀_lt : ∀ x ∈ D₀, x < q := fun x hx => ((hD₀ x).mp hx).1
    have hnc_D := periodic_lift_ncard_bounds q (by omega) Q D₀ hD₀_lt D hD
    have h3q_le_Q : 3 * q ≤ Q := le_trans (Nat.mul_le_mul_right q (by omega : 3 ≤ K_min)) ((Nat.le_div_iff_mul_le hq_pos).mp hK_ge)
    have hcyc_D := periodic_lift_cycConv_bounds q (by omega) Q h3q_le_Q D₀ hD₀_lt D₀ hD₀_lt D hD D hD
      (((f - 1 : ℕ) : ℝ) ^ 48 * ∏ i, L i) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 48) (Finset.prod_nonneg (fun i _ => hL i)))
      (((f + 1 : ℕ) : ℝ) ^ 48 * ∏ i, U_b i) hblk.2.1
    have hD₀_lo : M_const * p ^ 16 ≤ Set.ncard D₀ := by
      rw [hblk.1, hMconst_eq]
      have h1 := Finset.prod_le_prod (s := Finset.univ) (f := fun i : Fin 16 => m i * p) (g := fun i : Fin 16 => ∑ s : Fin (m i), Set.ncard (F i s))
        (fun i _ => by rw [show m i * p = ∑ _ : Fin (m i), p by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]]; exact Finset.sum_le_sum (fun s _ => (hF_card i s).1))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      calc f ^ 48 * (∏ i, m i) * p ^ 16 = f ^ 48 * ((∏ i, m i) * p ^ 16) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hD₀_hi : Set.ncard D₀ ≤ 2 ^ 16 * M_const * p ^ 16 := by
      rw [hblk.1, hMconst_eq]
      have h1 := Finset.prod_le_prod (s := Finset.univ) (f := fun i : Fin 16 => ∑ s : Fin (m i), Set.ncard (F i s)) (g := fun i : Fin 16 => m i * (2 * p))
        (fun i _ => by rw [show m i * (2 * p) = ∑ _ : Fin (m i), 2 * p by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]]; exact Finset.sum_le_sum (fun s _ => (hF_card i s).2))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at h1
      calc f ^ 48 * ∏ i, ∑ s, Set.ncard (F i s) ≤ f ^ 48 * ((∏ i, m i) * (2 ^ 16 * p ^ 16)) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 16 * (f ^ 48 * ∏ i, m i) * p ^ 16 := by ring
    let K := Q / q; let lam : ℝ := (Set.ncard D : ℝ) ^ 2 / (Q : ℝ)
    have hK_ge4r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hKmin hK_ge
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQp
    have hq_c : (q : ℝ) = (M_const : ℝ) * (p : ℝ) ^ 32 := by rw [hq_eq_nat]; push_cast; rfl
    have hQ_lo : (K : ℝ) * (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.div_mul_le_self Q q
    have hQ_hi : (Q : ℝ) < ((K : ℝ) + 1) * (q : ℝ) := by
      have h1 : Q < (K + 1) * q := by
        have := Nat.div_add_mod Q q; have := Nat.mod_lt Q hq_pos
        have : (K + 1) * q = q * (Q / q) + q := by dsimp only [K]; ring
        omega
      exact_mod_cast h1
    have hMconst_le_lam : ((K : ℝ) ^ 2 / ((K : ℝ) + 1)) * (M_const : ℝ) ≤ lam := by
      have hD_lo : (K : ℝ) * ((M_const : ℝ) * (p : ℝ) ^ 16) ≤ (Set.ncard D : ℝ) :=
        le_trans (b := (K : ℝ) * (Set.ncard D₀ : ℝ)) (mul_le_mul_of_nonneg_left (by exact_mod_cast hD₀_lo) (le_of_lt hK_rpos)) (by exact_mod_cast hnc_D.1)
      have hD2_lo : (K : ℝ) ^ 2 * (M_const : ℝ) * (q : ℝ) ≤ (Set.ncard D : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hD_lo 2
        rw [hq_c]; linarith [show ((K : ℝ) * ((M_const : ℝ) * (p : ℝ) ^ 16)) ^ 2 = (K : ℝ) ^ 2 * (M_const : ℝ) * ((M_const : ℝ) * (p : ℝ) ^ 32) by ring]
      dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hQ_rpos]
      calc (K : ℝ) ^ 2 * (M_const : ℝ) * (Q : ℝ) ≤ (K : ℝ) ^ 2 * (M_const : ℝ) * (((K : ℝ) + 1) * (q : ℝ)) := mul_le_mul_of_nonneg_left (le_of_lt hQ_hi) (by positivity)
        _ = ((K : ℝ) ^ 2 * (M_const : ℝ) * (q : ℝ)) * ((K : ℝ) + 1) := by ring
        _ ≤ (Set.ncard D : ℝ) ^ 2 * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_right hD2_lo (by positivity)
    have hlam_ge1 : 1 ≤ lam := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 / ((K : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hK_ge4r]
      have hM1 : (1 : ℝ) ≤ (M_const : ℝ) := by exact_mod_cast hMconst_pos
      exact le_trans (one_le_mul_of_one_le_of_one_le h1 hM1) hMconst_le_lam
    have hlam_le_Cden : lam ≤ C_den := by
      have hD_hi : (Set.ncard D : ℝ) ≤ ((K : ℝ) + 1) * ((2 : ℝ) ^ 16 * (M_const : ℝ) * (p : ℝ) ^ 16) :=
        le_trans (b := ((K : ℝ) + 1) * (Set.ncard D₀ : ℝ)) (by exact_mod_cast hnc_D.2) (mul_le_mul_of_nonneg_left (by exact_mod_cast hD₀_hi) (by positivity))
      have hD2_hi : (Set.ncard D : ℝ) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 32 * (M_const : ℝ) * (q : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_hi 2
        rw [hq_c]; linarith [show (((K : ℝ) + 1) * ((2 : ℝ) ^ 16 * (M_const : ℝ) * (p : ℝ) ^ 16)) ^ 2 = ((K : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 32 * (M_const : ℝ) * ((M_const : ℝ) * (p : ℝ) ^ 32) by ring]
      have hKr : ((K : ℝ) + 1) ^ 2 / (K : ℝ) ≤ 2 * (K_hi + 2) := by rw [div_le_iff₀ hK_rpos]; nlinarith only [hK_ge4r, hK_lt]
      refine le_trans ?_ (le_max_right _ _)
      dsimp only [lam]; rw [div_le_iff₀ hQ_rpos]
      calc (Set.ncard D : ℝ) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 32 * (M_const : ℝ) * (q : ℝ) := hD2_hi
        _ = (((K : ℝ) + 1) ^ 2 / (K : ℝ)) * (2 : ℝ) ^ 32 * (M_const : ℝ) * ((K : ℝ) * (q : ℝ)) := by field_simp
        _ ≤ 2 * (K_hi + 2) * (2 : ℝ) ^ 32 * (M_const : ℝ) * (Q : ℝ) := by
            have := mul_le_mul (mul_le_mul_of_nonneg_right hKr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 32 * (M_const : ℝ))) hQ_lo (by positivity) (by positivity); linarith
    have hqb := periodicLift_quotient_carry_and_boundary q (by omega) Q hQp D₀ hD₀_lt D hD
    have hMconst_lam_54 : (M_const : ℝ) ≤ (5 / (4 * (K : ℝ))) * lam := by
      have h1 : (4 * (K : ℝ)) / 5 ≤ (K : ℝ) ^ 2 / ((K : ℝ) + 1) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hK_ge4r]
      have h2 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M_const)) hMconst_le_lam) (by positivity : (0 : ℝ) ≤ 5 / (4 * (K : ℝ)))
      linarith [show 5 / (4 * (K : ℝ)) * (4 * (K : ℝ) / 5 * (M_const : ℝ)) = (M_const : ℝ) by field_simp]
    have hMconst_cast : (f : ℝ) ^ 48 * ∏ i : Fin 16, (m i : ℝ) = (M_const : ℝ) := by rw [hMconst_eq]; push_cast; rfl
    refine ⟨hnc_D.1, hnc_D.2, hlam_ge1, hlam_le_Cden, fun v hv => ⟨by linarith [(hcyc_D v hv).1], by linarith [(hcyc_D v hv).2]⟩, hqb.1, ?_, ?_, ?_⟩
    · -- Boundary-quotient pair count
      intro v hv; have h1 := hqb.2.1 (((f + 1 : ℕ) : ℝ) ^ 48 * ∏ i, U_b i) (fun r hr => (hblk.2.1 r hr).2) v hv
      refine ⟨by linarith, fun hflat => ?_⟩
      rw [mul_assoc, hMconst_cast] at hflat
      have h54 : 5 / (4 * (K : ℝ)) ≤ 5 / (4 * (K_min : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [(by exact_mod_cast hK_ge : (K_min : ℝ) ≤ (K : ℝ))])
      have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
      calc (cycPairConv Q _ v : ℝ) ≤ 2 * (((f + 1 : ℕ) : ℝ) ^ 48 * ∏ i, U_b i) := by linarith
        _ ≤ 2 * ((6 / 5) * ((5 / (4 * (K : ℝ))) * lam)) := by linarith [mul_le_mul_of_nonneg_left hMconst_lam_54 (by norm_num : (0 : ℝ) ≤ 6 / 5)]
        _ ≤ 2 * ((6 / 5) * ((5 / (4 * (K_min : ℝ))) * lam)) := by linarith [mul_le_mul_of_nonneg_right h54 hlam_nn]
        _ = (3 / (K_min : ℝ)) * lam := by field_simp; ring
    · -- Non-boundary-quotient boundary-filler pair count
      intro v hv
      let Bad : ℕ → ℕ → Prop := fun a r => (∃ r₀ : Fin 32, j_vec a r₀ = j_vec r r₀) ∨ (∃ i : Fin 16, j_cls a i = j_cls r i)
      have h1 := hqb.2.2 Bad (96 * ((f + 1 : ℕ) : ℝ) ^ 47 * ∏ i, U_b i) hblk.2.2.2.2 v hv
      refine ⟨by linarith, fun hflat => ?_⟩
      rw [mul_assoc, hMconst_cast] at hflat
      calc (cycPairConv Q _ v : ℝ) ≤ (K : ℝ) * (96 * ((f + 1 : ℕ) : ℝ) ^ 47 * ∏ i, U_b i) := by linarith
        _ = (96 / ((f + 1 : ℕ) : ℝ)) * (K : ℝ) * (((f + 1 : ℕ) : ℝ) ^ 48 * ∏ i, U_b i) := by field_simp
        _ ≤ (96 / ((f + 1 : ℕ) : ℝ)) * (K : ℝ) * ((6 / 5) * (M_const : ℝ)) := mul_le_mul_of_nonneg_left hflat (by positivity)
        _ ≤ (96 / ((f + 1 : ℕ) : ℝ)) * (K : ℝ) * ((6 / 5) * ((5 / (4 * (K : ℝ))) * lam)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMconst_lam_54 (by norm_num)) (by positivity)
        _ = (144 / ((f + 1 : ℕ) : ℝ)) * lam := by field_simp; ring
    · -- Weighted older-set cap via periodicLift48_fold_weight_bound
      intro j v hv
      let S_all : Set (Fin 16 → ZMod p × ZMod p) := Set.ofPred (fun z => ∀ i, (U z) i - f_tr i (U z) ∈ F_all i)
      have hD_in : ∀ x ∈ D, x < Q ∧ u_dec₀ x ∈ S_all := fun x hx => by
        have h1 := (hD x).mp hx; rcases ((hD₀ (x % q)).mp h1.2).2 with ⟨σ, _, hσ⟩
        have hu_mq : u_dec₀ (x % q) = u_dec₀ x := funext (fun i => by
          dsimp only [u_dec₀]
          have hmd : ∀ r : Fin 32, ((x % q) / (p * f) ^ r.val) % p = (x / (p * f) ^ r.val) % p := fun r => by
            rcases (show (p * f) ^ r.val * (p * f) ∣ q by rw [hq, hq_vec, ← pow_succ]; exact dvd_mul_of_dvd_left (pow_dvd_pow (p * f) r.isLt) q_cls) with ⟨t, ht⟩
            have hx1 : x = x % q + (p * f) ^ r.val * ((p * f) * (t * (x / q))) := by
              calc x = x % q + q * (x / q) := (Nat.mod_add_div x q).symm
                _ = x % q + (p * f) ^ r.val * ((p * f) * (t * (x / q))) := by rw [ht]; ring
            have hx2 : x / (p * f) ^ r.val = (x % q) / (p * f) ^ r.val + (p * f) * (t * (x / q)) := by
              conv_lhs => rw [hx1]; rw [Nat.add_mul_div_left _ _ (pow_pos (Nat.mul_pos hp_prime.pos (by omega)) r.val)]
            rw [hx2, show p * f * (t * (x / q)) = p * (f * (t * (x / q))) by ring, Nat.add_mul_mod_self_left]
          exact Prod.ext (congrArg Nat.cast (hmd ⟨2 * i.val, by omega⟩)) (congrArg Nat.cast (hmd ⟨2 * i.val + 1, by omega⟩)))
        exact ⟨h1.1, by rw [← hu_mq, ← hu_eq]; exact fun i => ⟨σ i, hσ i⟩⟩
      have hM_bound : ∀ w, finsum (Set.indicator S_all (fun z => W_tilde j (w - z))) ≤ α_norm j * C' * (Real.log (p : ℝ)) ^ 3 := fun w => by
        have hscale : finsum (Set.indicator S_all (fun z => W_tilde j (w - z))) = α_norm j * finsum (Set.indicator S_all (fun z => W_hat j (w - z))) := by
          rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
          by_cases hz : z ∈ S_all
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; dsimp only [W_hat]
            have hαp : 0 < α_norm j := lt_of_lt_of_le zero_lt_one (hα_ge1 j); field_simp
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
        rw [hscale]; linarith [mul_le_mul_of_nonneg_left (hf_peel j w) (le_trans zero_le_one (hα_ge1 j))]
      have hunfold := (periodicLift48_fold_weight_bound p hp_prime f hf m hm q_vec hq_vec q_cls hq_cls q hq Q hQp
        u_dec₀ (fun _ _ => rfl) (W j) (hW j) (W_tilde j) (fun _ => rfl)).2.2 S_all D hD_in _ hM_bound v hv
      have hsq1 : 1 ≤ sqK := by
        dsimp only [sqK]; rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith only [hKhi_pos, (by exact_mod_cast hMconst_pos : (1 : ℝ) ≤ (M_const : ℝ))]
      have hsqQ : Real.sqrt (Q : ℝ) ≤ sqK * (p : ℝ) ^ 16 := by
        have h1 : (Q : ℝ) ≤ (K_hi + 2) * (M_const : ℝ) * ((p : ℝ) ^ 16) ^ 2 := by
          rw [show ((f ^ 32 * q_cls : ℕ) : ℝ) = (M_const : ℝ) by rw [hq_cls_eq]] at hQ_le_p32
          linarith [show ((p : ℝ) ^ 16) ^ 2 = (p : ℝ) ^ 32 by ring]
        calc Real.sqrt (Q : ℝ) ≤ Real.sqrt ((K_hi + 2) * (M_const : ℝ) * ((p : ℝ) ^ 16) ^ 2) := Real.sqrt_le_sqrt h1
          _ = sqK * (p : ℝ) ^ 16 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg (le_of_lt hp_rpos) 16)]
      have hα_le : α_norm j ≤ sqK * (1 + SJ j / Real.sqrt (Q : ℝ)) := by
        dsimp only [α_norm]
        have hinv : 1 / (p : ℝ) ^ 16 ≤ sqK / Real.sqrt (Q : ℝ) := by rw [div_le_div_iff₀ (pow_pos hp_rpos 16) (Real.sqrt_pos.mpr hQ_rpos)]; linarith
        have ht2 : SJ j / (p : ℝ) ^ 16 ≤ sqK * (SJ j / Real.sqrt (Q : ℝ)) := by
          calc SJ j / (p : ℝ) ^ 16 = SJ j * (1 / (p : ℝ) ^ 16) := by ring
            _ ≤ SJ j * (sqK / Real.sqrt (Q : ℝ)) := mul_le_mul_of_nonneg_left hinv (hSJ_nn j)
            _ = sqK * (SJ j / Real.sqrt (Q : ℝ)) := by ring
        linarith
      have hlog3 : (Real.log (p : ℝ)) ^ 3 ≤ (Real.log (Q : ℝ)) ^ 3 := pow_le_pow_left₀ hlogp_nn hlogp_le 3
      have hRHS_nn : 0 ≤ 1 + SJ j / Real.sqrt (Q : ℝ) := by linarith [div_nonneg (hSJ_nn j) (Real.sqrt_nonneg (Q : ℝ))]
      calc (Finset.range Q).sum (Set.indicator D (fun x => W j ((v + Q - x) % Q)))
          ≤ (2 : ℝ) ^ 32 * (α_norm j * C' * (Real.log (p : ℝ)) ^ 3) := hunfold
        _ ≤ (2 : ℝ) ^ 32 * ((sqK * (1 + SJ j / Real.sqrt (Q : ℝ))) * C' * (Real.log (Q : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hα_le (le_of_lt hC'_pos)) hlog3 (pow_nonneg hlogp_nn 3) (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ 32 * C' * sqK) * (Real.log (Q : ℝ)) ^ 3 * (1 + SJ j / Real.sqrt (Q : ℝ)) := by ring
        _ ≤ C_old * (Real.log (Q : ℝ)) ^ 3 * (1 + SJ j / Real.sqrt (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (le_trans hlogp_nn hlogp_le) 3)) hRHS_nn
  · classical
    intro δ hδ_pos hδ_lt C₀ hC₀ C_old hCold
    let K₀ := Nat.floor (2 * C₀); have hK₀_ge2 : 2 ≤ K₀ := Nat.le_floor (by push_cast; linarith)
    have hK₀_le : (K₀ : ℝ) ≤ 2 * C₀ := Nat.floor_le (by linarith)
    let C_hash : ℝ := 192 * C₀ / δ
    have hChash_ge1 : (1 : ℝ) ≤ C_hash := by dsimp only [C_hash]; rw [le_div_iff₀ hδ_pos]; linarith
    let M_comb : ℝ := ((K₀ + 1 : ℕ) : ℝ) ^ 2 * ((K₀ : ℝ) ^ K₀)
    have hMcomb_nn : 0 ≤ M_comb := by positivity
    let a₄ : ℝ := δ / (96 * C₀); have ha₄_pos : 0 < a₄ := by positivity
    let M₄ : ℝ := 4 * Real.exp 1 * C_old * ((3 : ℝ) / a₄) ^ 3
    have hM₄_nn : 0 ≤ M₄ := by positivity
    let Q₁ : ℕ := max (max 3 (15 ^ 15)) (max (Nat.ceil ((2 : ℝ) ^ ((6 * C₀) / δ)))
        (max (Nat.ceil (M_comb ^ (6 / δ))) (Nat.ceil (M₄ ^ ((96 * C₀) / δ)))))
    refine ⟨Q₁, C_hash, hChash_ge1, fun Q hQ D hD_lt hcyc T₀ hT₀ τ₀ r hr W hW hW_old => ?_⟩
    let q : ℝ := (Q : ℝ)
    have hQ_ge3 : 3 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
    have hq1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 1 ≤ Q)
    have hqp : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < Q)
    have hT₀' : (T₀ : ℝ) ≤ q ^ (δ / 2) := hT₀
    have hrpow_inv : ∀ (A a : ℝ), 0 ≤ A → 0 < a → A ^ (1 / a) ≤ q → A ≤ q ^ a := fun A a hA ha hle => by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hle (le_of_lt ha)
      rw [← Real.rpow_mul hA, one_div_mul_cancel (ne_of_gt ha), Real.rpow_one] at h2; exact h2
    have hQ_rpow1 : 2 ≤ q ^ (δ / (6 * C₀)) := hrpow_inv 2 (δ / (6 * C₀)) (by norm_num) (by positivity) (by
      rw [one_div_div]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ)))
    have hQ_comb : M_comb ≤ q ^ (δ / 6) := hrpow_inv M_comb (δ / 6) hMcomb_nn (by positivity) (by
      rw [one_div_div]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hQ)))
    have hQ_log5 : (Real.log q) ^ 5 ≤ q ^ ((2 : ℝ) / 3) := by
      have h1 := log_pow_le_const_mul_rpow 5 (by omega) ((1 : ℝ) / 3) (by norm_num) q hq1
      change (Real.log q) ^ 5 ≤ (((5 : ℕ) : ℝ) / ((1 : ℝ) / 3)) ^ 5 * q ^ ((1 : ℝ) / 3) at h1
      rw [show (((5 : ℕ) : ℝ) / ((1 : ℝ) / 3)) ^ 5 = (15 : ℝ) ^ 5 by norm_num] at h1
      have h15 : (15 : ℝ) ^ 5 ≤ q ^ ((1 : ℝ) / 3) := hrpow_inv ((15 : ℝ) ^ 5) ((1 : ℝ) / 3) (by positivity) (by norm_num) (by
        have hcast : ((15 ^ 15 : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ)
        push_cast at hcast; rw [show (1 : ℝ) / ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith [show ((15 : ℝ) ^ 5) ^ 3 = (15 : ℝ) ^ 15 by ring])
      calc (Real.log q) ^ 5 ≤ (15 : ℝ) ^ 5 * q ^ ((1 : ℝ) / 3) := h1
        _ ≤ q ^ ((1 : ℝ) / 3) * q ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h15 (Real.rpow_nonneg (le_of_lt hqp) _)
        _ = q ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hqp]; norm_num
    have hQ_log3 : 4 * Real.exp 1 * C_old * (Real.log q) ^ 3 ≤ q ^ (δ / (48 * C₀)) := by
      have h1 := log_pow_le_const_mul_rpow 3 (by omega) a₄ ha₄_pos q hq1
      change (Real.log q) ^ 3 ≤ (((3 : ℕ) : ℝ) / a₄) ^ 3 * q ^ a₄ at h1
      have hM_le : M₄ ≤ q ^ a₄ := hrpow_inv M₄ a₄ hM₄_nn ha₄_pos (by
        rw [show (1 : ℝ) / a₄ = (96 * C₀) / δ by dsimp only [a₄]; field_simp]
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hQ)))
      calc 4 * Real.exp 1 * C_old * (Real.log q) ^ 3 ≤ 4 * Real.exp 1 * C_old * ((((3 : ℕ) : ℝ) / a₄) ^ 3 * q ^ a₄) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = M₄ * q ^ a₄ := by dsimp only [M₄]; norm_num; ring
        _ ≤ q ^ a₄ * q ^ a₄ := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (le_of_lt hqp) _)
        _ = q ^ (δ / (48 * C₀)) := by rw [← Real.rpow_add hqp]; congr 1; dsimp only [a₄]; field_simp; ring
    let H := Nat.floor (q ^ (δ / (6 * C₀)))
    have hH_ge2 : 2 ≤ H := Nat.le_floor hQ_rpow1; have hH_ge1 : 1 ≤ H := by omega
    have hH_le : (H : ℝ) ≤ q ^ (δ / (6 * C₀)) := Nat.floor_le (Real.rpow_nonneg (le_of_lt hqp) _)
    rcases randomHash_exists_weighted_cap δ hδ_pos hδ_lt C₀ hC₀ C_old hCold Q hQ_ge3 hQ_rpow1 hQ_log3 D T₀ hT₀ τ₀ r (le_trans hr hQ_log5) W hW hW_old with ⟨h, hh_cap⟩
    refine ⟨H, hH_ge1, hH_le, by change q ^ (δ / (6 * C₀)) - 1 < (H : ℝ); linarith [Nat.lt_floor_add_one (q ^ (δ / (6 * C₀)))], h, ?_, ?_, ?_, hh_cap⟩
    · push_cast
      have hH_le2 : (H : ℝ) ≤ q ^ (δ / 2) := le_trans hH_le (Real.rpow_le_rpow_of_exponent_le hq1
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hδ_pos, hC₀]))
      calc (T₀ : ℝ) * (H : ℝ) ≤ q ^ (δ / 2) * q ^ (δ / 2) := mul_le_mul hT₀' hH_le2 (Nat.cast_nonneg H) (Real.rpow_nonneg (le_of_lt hqp) _)
        _ = q ^ δ := by rw [← Real.rpow_add hqp]; congr 1; ring
    · intro P hP
      have hP_card : ∀ v < Q, (∀ xy ∈ P v, xy.1 < Q ∧ xy.2 < Q ∧ (xy.2, xy.1) ∈ P v) ∧ Set.ncard (P v) ≤ K₀ := fun v hv => by
        refine ⟨fun xy hxy => ⟨hD_lt xy.1 (hP v hv xy hxy).1, hD_lt xy.2 (hP v hv xy hxy).2.1, (hP v hv xy hxy).2.2.2⟩, Nat.le_floor (le_trans (Nat.cast_le.mpr ?_) (hcyc v hv))⟩
        have hs_eq : ∀ n, sumConv (indicatorOne D) (indicatorOne D) n = ((Finset.HasAntidiagonal.antidiagonal n).filter (fun xy : ℕ × ℕ => xy.1 ∈ D ∧ xy.2 ∈ D)).card := fun n => by
          unfold sumConv; rw [Finset.card_eq_sum_ones, Finset.sum_filter]; apply Finset.sum_congr rfl; intro xy _
          dsimp only [indicatorOne]; by_cases h1 : xy.1 ∈ D <;> by_cases h2 : xy.2 ∈ D <;> simp [h1, h2]
        have hP_fin : (P v).Finite := ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)).subset (fun xy hxy => ⟨hD_lt xy.1 (hP v hv xy hxy).1, hD_lt xy.2 (hP v hv xy hxy).2.1⟩)
        rw [Set.ncard_eq_toFinset_card (P v) hP_fin]; unfold cycConv; rw [hs_eq v, hs_eq (v + Q),
          ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun xy h1 h2 => by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h1).1
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h2).1; omega))]
        apply Finset.card_le_card; intro xy hxy; have hp := hP v hv xy ((hP_fin.mem_toFinset).mp hxy)
        have hxQ := hD_lt xy.1 hp.1; have hyQ := hD_lt xy.2 hp.2.1; have hd := Nat.div_add_mod (xy.1 + xy.2) Q; rw [hp.2.2.1] at hd
        have hqle : (xy.1 + xy.2) / Q ≤ 1 := by have := Nat.div_lt_of_lt_mul (show xy.1 + xy.2 < Q * 2 by omega); omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [h0] at hd; omega), hp.1, hp.2.1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [h1] at hd; omega), hp.1, hp.2.1⟩)
      have href := symmetric_pair_refinement_count Q K₀ (by omega) T₀ H hH_ge1 τ₀ h P hP_card
      have hfactor : (((K₀ + 1) ^ 2 * K₀ ^ K₀ * H ^ K₀ : ℕ) : ℝ) ≤ q ^ (δ / 2) := by
        push_cast
        have hH_pow : (H : ℝ) ^ K₀ ≤ q ^ (δ / 3) :=
          calc (H : ℝ) ^ K₀ ≤ (q ^ (δ / (6 * C₀))) ^ K₀ := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le K₀
            _ = q ^ ((δ / (6 * C₀)) * (K₀ : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqp)]
            _ ≤ q ^ (δ / 3) := Real.rpow_le_rpow_of_exponent_le hq1 (by
                have h1 := mul_le_mul_of_nonneg_left hK₀_le (show 0 ≤ δ / (6 * C₀) by positivity)
                have h2 : (δ / (6 * C₀)) * (2 * C₀) = δ / 3 := by field_simp; ring
                linarith)
        have hQ_comb' : ((K₀ : ℝ) + 1) ^ 2 * (K₀ : ℝ) ^ K₀ ≤ q ^ (δ / 6) := by
          rw [← (show M_comb = ((K₀ : ℝ) + 1) ^ 2 * (K₀ : ℝ) ^ K₀ by dsimp only [M_comb]; push_cast; rfl)]; exact hQ_comb
        calc (((K₀ : ℝ) + 1) ^ 2 * (K₀ : ℝ) ^ K₀) * (H : ℝ) ^ K₀ ≤ q ^ (δ / 6) * q ^ (δ / 3) :=
              mul_le_mul hQ_comb' hH_pow (pow_nonneg (Nat.cast_nonneg H) K₀) (Real.rpow_nonneg (le_of_lt hqp) _)
          _ = q ^ (δ / 2) := by rw [← Real.rpow_add hqp]; congr 1; ring
      have hrpow_half : q ^ (δ / 2) * q ^ (δ / 2) = q ^ δ := by rw [← Real.rpow_add hqp]; congr 1; ring
      refine ⟨fun hL0 => ?_, fun hS0 => ?_⟩
      · have hM1_cast := (Nat.cast_le (α := ℝ)).mpr href.1; rw [Nat.cast_mul] at hM1_cast
        have hM1 : _ ≤ q ^ δ := le_trans hM1_cast (le_trans (mul_le_mul (hL0 : _ ≤ q ^ (δ / 2)) hfactor (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hqp) _)) (le_of_eq hrpow_half))
        exact ⟨hM1, le_trans ((Nat.cast_le (α := ℝ)).mpr href.2.1) hM1⟩
      · have hS1_cast := (Nat.cast_le (α := ℝ)).mpr href.2.2; rw [Nat.cast_mul] at hS1_cast
        exact le_trans hS1_cast (le_trans (mul_le_mul (hS0 : _ ≤ q ^ (δ / 2)) hfactor (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hqp) _)) (le_of_eq hrpow_half))
    · intro v _
      have hfb : (Set.ofPred (fun xy : ℕ × ℕ => xy.1 ∈ D ∧ xy.2 ∈ D)).Finite :=
        ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)).subset (fun _ hxy => ⟨hD_lt _ hxy.1, hD_lt _ hxy.2⟩)
      exact ⟨fun _ _ => Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (hfb.subset (fun _ h => ⟨h.1, h.2.1⟩)),
             Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (hfb.subset (fun _ h => ⟨h.1, h.2.1⟩))⟩

end

end Erdos66
