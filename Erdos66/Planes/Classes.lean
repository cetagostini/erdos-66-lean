module

public import Erdos66.Planes.Parabolas
public import Erdos66.Planes.Patches

/-! # Flatness and multiplicity for the patched classes -/

@[expose] public section

namespace Erdos66

/-- The s-th patched parabola class F_s in (ZMod p)², formed by combining the nonzero-abscissa
points of the scaled parabola of slope t₀ + s with the patch points (0, z s t) for s < t and (0, -(z
t s)) for t < s. -/
noncomputable def patchedClass :
    ∀ (m : ℕ), ∀ (p : ℕ), ZMod p → (Fin m → Fin m → ZMod p) → Fin m → Set (Prod (ZMod p) (ZMod p)) :=
  fun (m : ℕ) (p : ℕ) (t₀ : ZMod p) (z : Fin m → Fin m →
    ZMod p) (s : Fin m) => Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => (Prod.fst q ≠ (0 : ZMod p) ∧
    Prod.snd q = (Prod.fst q) ^ 2 * ZMod.inv p (t₀ + (Fin.val s : ZMod p))) ∨
    (Prod.fst q = (0 : ZMod p) ∧ ((∃ (t : Fin m), Fin.val s < Fin.val t ∧ Prod.snd q = z s t) ∨
    (∃ (t : Fin m), Fin.val t < Fin.val s ∧ Prod.snd q = -(z t s)))))

/-- The nonzero-abscissa part of the s-th scaled parabola in (ZMod p)², consisting of points (x, x²
* (t₀ + s)⁻¹) with x ≠ 0. -/
noncomputable def patchedParabolaPart :
    ∀ (m : ℕ), ∀ (p : ℕ), ZMod p → Fin m → Set (Prod (ZMod p) (ZMod p)) :=
  fun (m : ℕ) (p : ℕ) (t₀ : ZMod p) (s : Fin m) => Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) =>
    Prod.fst q ≠ (0 : ZMod p) ∧ Prod.snd q = (Prod.fst q) ^ 2 * ZMod.inv p (t₀ + (Fin.val s : ZMod p)))

/-- For disjoint pairs of subsets A₁, A₂ and B₁, B₂ of (ZMod p)², the number of ordered
representations of (a, b) from (A₁ ∪ A₂) × (B₁ ∪ B₂) splits as the sum of the four cross-component
representation counts. -/
theorem repCount_union_decomp :
    ∀ (p : ℕ), Nat.Prime p → ∀ (A₁ : Set (Prod (ZMod p) (ZMod p))),
      ∀ (A₂ : Set (Prod (ZMod p) (ZMod p))), ∀ (B₁ : Set (Prod (ZMod p) (ZMod p))),
      ∀ (B₂ : Set (Prod (ZMod p) (ZMod p))), Disjoint A₁ A₂ → Disjoint B₁ B₂ → ∀ (a : ZMod p),
      ∀ (b : ZMod p), Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ Set.union A₁ A₂ ∧ Prod.snd r ∈ Set.union B₁ B₂ ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)) = Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p)
      (ZMod p)) (Prod (ZMod p) (ZMod p))) => Prod.fst r ∈ A₁ ∧ Prod.snd r ∈ B₁ ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)) + Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p)
      (ZMod p)) (Prod (ZMod p) (ZMod p))) => Prod.fst r ∈ A₁ ∧ Prod.snd r ∈ B₂ ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)) + Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p)
      (ZMod p)) (Prod (ZMod p) (ZMod p))) => Prod.fst r ∈ A₂ ∧ Prod.snd r ∈ B₁ ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)) + Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p)
      (ZMod p)) (Prod (ZMod p) (ZMod p))) => Prod.fst r ∈ A₂ ∧ Prod.snd r ∈ B₂ ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)) := by
  intro p hp A₁ A₂ B₁ B₂ hA hB a b
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set R : Set (Prod (ZMod p) (ZMod p)) → Set (Prod (ZMod p) (ZMod p)) →
      Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
    fun (X : Set (Prod (ZMod p) (ZMod p))) (Y : Set (Prod (ZMod p) (ZMod p))) =>
      Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ X ∧ r.2 ∈ Y ∧ r.1 + r.2 = Prod.mk a b)
  have h1 : R (A₁ ∪ A₂) (B₁ ∪ B₂) = (R A₁ B₁ ∪ R A₁ B₂) ∪ (R A₂ B₁ ∪ R A₂ B₂) := by
    ext r
    simp only [R, Set.mem_union, Set.mem_ofPred]
    tauto
  have hdisj_outer : Disjoint (R A₁ B₁ ∪ R A₁ B₂) (R A₂ B₁ ∪ R A₂ B₂) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    have h1A : r.1 ∈ A₁ := hr1.elim (fun (h : r ∈ R A₁ B₁) => h.1) (fun (h : r ∈ R A₁ B₂) => h.1)
    have h2A : r.1 ∈ A₂ := hr2.elim (fun (h : r ∈ R A₂ B₁) => h.1) (fun (h : r ∈ R A₂ B₂) => h.1)
    exact Set.disjoint_left.mp hA h1A h2A
  have hdisj_1 : Disjoint (R A₁ B₁) (R A₁ B₂) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    exact Set.disjoint_left.mp hB hr1.2.1 hr2.2.1
  have hdisj_2 : Disjoint (R A₂ B₁) (R A₂ B₂) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    exact Set.disjoint_left.mp hB hr1.2.1 hr2.2.1
  change Set.ncard (R (A₁ ∪ A₂) (B₁ ∪ B₂)) =
    Set.ncard (R A₁ B₁) + Set.ncard (R A₁ B₂) + Set.ncard (R A₂ B₁) + Set.ncard (R A₂ B₂)
  rw [h1,
      Set.ncard_union_eq hdisj_outer (Set.toFinite (R A₁ B₁ ∪ R A₁ B₂)) (Set.toFinite (R A₂ B₁ ∪ R A₂ B₂)),
      Set.ncard_union_eq hdisj_1 (Set.toFinite (R A₁ B₁)) (Set.toFinite (R A₁ B₂)),
      Set.ncard_union_eq hdisj_2 (Set.toFinite (R A₂ B₁)) (Set.toFinite (R A₂ B₂))]
  ring

/-- The zero-abscissa patch points of the s-th class in (ZMod p)², consisting of points (0,
patchHeight m p z s r) for r ≠ s. -/
noncomputable def patchedZeroPart :
    ∀ (m : ℕ), ∀ (p : ℕ), (Fin m → Fin m → ZMod p) → Fin m → Set (Prod (ZMod p) (ZMod p)) :=
  fun (m : ℕ) (p : ℕ) (z : Fin m → Fin m → ZMod p) (s : Fin m) =>
    Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => Prod.fst q = (0 : ZMod p) ∧ ∃ (r : Fin m), r ≠ s ∧
    Prod.snd q = patchHeight m p z s r)

/-- For m ≥ 2, a prime p > m, nonzero slopes t₀ + s, and a ≠ 0, removing the zero-abscissa point (0,
0) from each scaled parabola lowers the modular sum ∑_{s + t ≡ h mod m} R_{P_s, P_t}(a, b) by at
most 2. -/
theorem patchedClass_parabola_zero_drop_le_two :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → m < p → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p)) → ∀ (a : ZMod p), a ≠ (0 : ZMod p) → ∀ (b : ZMod p),
      ∀ (h : ZMod m), Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedParabolaPart m p t₀ (Prod.fst st) ∧
      Prod.snd r ∈ patchedParabolaPart m p t₀ (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b))) ≤ Finset.sum (Finset.filter (fun (st : Prod (Fin m)
      (Fin m)) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (t₀ + (Fin.val (Prod.fst st) : ZMod p))) (Prod.fst r) ∧
      Membership.mem (scaledParabola p (t₀ + (Fin.val (Prod.snd st) : ZMod p))) (Prod.snd r) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b))) ∧ Finset.sum (Finset.filter (fun (st : Prod (Fin m)
      (Fin m)) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (t₀ + (Fin.val (Prod.fst st) : ZMod p))) (Prod.fst r) ∧
      Membership.mem (scaledParabola p (t₀ + (Fin.val (Prod.snd st) : ZMod p))) (Prod.snd r) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b))) ≤ Finset.sum (Finset.filter (fun (st : Prod (Fin m)
      (Fin m)) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedParabolaPart m p t₀ (Prod.fst st) ∧
      Prod.snd r ∈ patchedParabolaPart m p t₀ (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b))) + 2 := by
  intro m hm p hp hm_lt t₀ hu_nz a ha b h
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hm_ne0 : NeZero m := ⟨by omega⟩
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  have hu_inj : Function.Injective u := by
    intro s1 s2 heq
    have hcast : (s1.val : ZMod p) = (s2.val : ZMod p) := add_left_cancel heq
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt (lt_trans s1.isLt hm_lt),
        ← ZMod.val_natCast_of_lt (lt_trans s2.isLt hm_lt), hcast]
  set S : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => ((st.1.val + st.2.val : ℕ) : ZMod m) = h)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  set Afull : Prod (Fin m) (Fin m) → Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
    fun (st : Prod (Fin m) (Fin m)) => Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (u st.1)) r.1 ∧
      Membership.mem (scaledParabola p (u st.2)) r.2 ∧ r.1 + r.2 = Prod.mk a b)
  set Astar : Prod (Fin m) (Fin m) → Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
    fun (st : Prod (Fin m) (Fin m)) => Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧
      r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b)
  have hsub : ∀ (st : Prod (Fin m) (Fin m)), Astar st ⊆ Afull st := by
    intro st r ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
    exact ⟨⟨r.1.1, Prod.ext rfl hy1.symm⟩, ⟨r.2.1, Prod.ext rfl hy2.symm⟩, hsum⟩
  constructor
  · apply Finset.sum_le_sum
    intro st hst
    exact Set.ncard_le_ncard (hsub st) (Set.toFinite (Afull st))
  · set B1 : Finset (Prod (Fin m) (Fin m)) :=
      Finset.filter (fun (st : Prod (Fin m) (Fin m)) => a ^ 2 * ZMod.inv p (u st.2) = b) S
    set B2 : Finset (Prod (Fin m) (Fin m)) :=
      Finset.filter (fun (st : Prod (Fin m) (Fin m)) => a ^ 2 * ZMod.inv p (u st.1) = b) S
    have hB1_le1 : B1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hmod1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hmod2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
      have hinv : (u p1.2)⁻¹ = (u p2.2)⁻¹ := mul_left_cancel₀ (pow_ne_zero 2 ha) (h1.trans h2.symm)
      have ht : p1.2 = p2.2 := hu_inj (inv_injective hinv)
      have hs : p1.1 = p2.1 := by
        have hcast : (p1.1.val : ZMod m) = (p2.1.val : ZMod m) := by
          have e1 : (p1.1.val : ZMod m) + (p1.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hmod1
          have e2 : (p2.1.val : ZMod m) + (p2.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hmod2
          rw [ht] at e1
          exact add_right_cancel (e1.trans e2.symm)
        apply Fin.ext
        rw [← ZMod.val_natCast_of_lt p1.1.isLt, ← ZMod.val_natCast_of_lt p2.1.isLt, hcast]
      exact Prod.ext hs ht
    have hB2_le1 : B2.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hmod1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hmod2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
      have hinv : (u p1.1)⁻¹ = (u p2.1)⁻¹ := mul_left_cancel₀ (pow_ne_zero 2 ha) (h1.trans h2.symm)
      have hs : p1.1 = p2.1 := hu_inj (inv_injective hinv)
      have ht : p1.2 = p2.2 := by
        have hcast : (p1.2.val : ZMod m) = (p2.2.val : ZMod m) := by
          have e1 : (p1.1.val : ZMod m) + (p1.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hmod1
          have e2 : (p2.1.val : ZMod m) + (p2.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hmod2
          rw [hs] at e1
          exact add_left_cancel (e1.trans e2.symm)
        apply Fin.ext
        rw [← ZMod.val_natCast_of_lt p1.2.isLt, ← ZMod.val_natCast_of_lt p2.2.isLt, hcast]
      exact Prod.ext hs ht
    have hdiff_le : ∀ st ∈ S,
        Set.ncard (Afull st) ≤ Set.ncard (Astar st) + (if st ∈ B1 then 1 else 0) + (if st ∈ B2 then 1 else 0) := by
      intro st hst
      set D1 : Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
        Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) => r ∈ Afull st ∧ r.1.1 = 0)
      set D2 : Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
        Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) => r ∈ Afull st ∧ r.2.1 = 0)
      have hcov : Afull st ⊆ Astar st ∪ (D1 ∪ D2) := by
        intro r hr
        by_cases h1 : r.1.1 = 0
        · right; left; exact ⟨hr, h1⟩
        · by_cases h2 : r.2.1 = 0
          · right; right; exact ⟨hr, h2⟩
          · left
            rcases hr with ⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩
            exact ⟨⟨h1, by rw [← hx]⟩, ⟨h2, by rw [← hy]⟩, hsum⟩
      have hD1 : Set.ncard D1 ≤ if st ∈ B1 then 1 else 0 := by
        by_cases hmem : st ∈ B1
        · rw [ite_eq_left hmem]
          set sing1 : Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
            {Prod.mk (Prod.mk (0 : ZMod p) (0 : ZMod p)) (Prod.mk a b)}
          have hsub1 : D1 ⊆ sing1 := by
            intro r ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩, hr1⟩
            have hx0 : x = 0 := by rw [← hx] at hr1; exact hr1
            have hr1_eq : r.1 = Prod.mk 0 0 := by rw [← hx, hx0]; simp
            have hr2_eq : r.2 = Prod.mk a b := by rw [hr1_eq, Prod.mk_zero_zero, zero_add] at hsum; exact hsum
            exact Prod.ext hr1_eq hr2_eq
          exact le_trans (Set.ncard_le_ncard hsub1 (Set.toFinite sing1)) (by rw [Set.ncard_singleton])
        · rw [ite_eq_right hmem]
          have hemp : D1 = ∅ := by
            ext r; simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩, hr1⟩
            have hx0 : x = 0 := by rw [← hx] at hr1; exact hr1
            have hy_eq : y = a := by
              have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum
              have hr21 : r.2.1 = y := by rw [← hy]
              rw [hr1, hr21, zero_add] at h1; exact h1
            have hb_eq : a ^ 2 * ZMod.inv p (u st.2) = b := by
              have h2 : r.1.2 + r.2.2 = b := congrArg Prod.snd hsum
              have hr12 : r.1.2 = 0 := by rw [← hx, hx0]; simp
              have hr22 : r.2.2 = a ^ 2 * ZMod.inv p (u st.2) := by rw [← hy, hy_eq]
              rw [hr12, hr22, zero_add] at h2; exact h2
            exact hmem (Finset.mem_filter.mpr ⟨hst, hb_eq⟩)
          rw [hemp, Set.ncard_empty]
      have hD2 : Set.ncard D2 ≤ if st ∈ B2 then 1 else 0 := by
        by_cases hmem : st ∈ B2
        · rw [ite_eq_left hmem]
          set sing2 : Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
            {Prod.mk (Prod.mk a b) (Prod.mk (0 : ZMod p) (0 : ZMod p))}
          have hsub1 : D2 ⊆ sing2 := by
            intro r ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩, hr2⟩
            have hy0 : y = 0 := by rw [← hy] at hr2; exact hr2
            have hr2_eq : r.2 = Prod.mk 0 0 := by rw [← hy, hy0]; simp
            have hr1_eq : r.1 = Prod.mk a b := by rw [hr2_eq, Prod.mk_zero_zero, add_zero] at hsum; exact hsum
            exact Prod.ext hr1_eq hr2_eq
          exact le_trans (Set.ncard_le_ncard hsub1 (Set.toFinite sing2)) (by rw [Set.ncard_singleton])
        · rw [ite_eq_right hmem]
          have hemp : D2 = ∅ := by
            ext r; simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩, hr2⟩
            have hy0 : y = 0 := by rw [← hy] at hr2; exact hr2
            have hx_eq : x = a := by
              have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum
              have hr11 : r.1.1 = x := by rw [← hx]
              rw [hr11, hr2, add_zero] at h1; exact h1
            have hb_eq : a ^ 2 * ZMod.inv p (u st.1) = b := by
              have h2 : r.1.2 + r.2.2 = b := congrArg Prod.snd hsum
              have hr12 : r.1.2 = a ^ 2 * ZMod.inv p (u st.1) := by rw [← hx, hx_eq]
              have hr22 : r.2.2 = 0 := by rw [← hy, hy0]; simp
              rw [hr12, hr22, add_zero] at h2; exact h2
            exact hmem (Finset.mem_filter.mpr ⟨hst, hb_eq⟩)
          rw [hemp, Set.ncard_empty]
      calc Set.ncard (Afull st)
          ≤ Set.ncard (Astar st ∪ (D1 ∪ D2)) := Set.ncard_le_ncard hcov (Set.toFinite (Astar st ∪ (D1 ∪ D2)))
        _ ≤ Set.ncard (Astar st) + Set.ncard (D1 ∪ D2) := Set.ncard_union_le (Astar st) (D1 ∪ D2)
        _ ≤ Set.ncard (Astar st) + (Set.ncard D1 + Set.ncard D2) :=
            Nat.add_le_add_left (Set.ncard_union_le D1 D2) (Set.ncard (Astar st))
        _ ≤ Set.ncard (Astar st) + ((if st ∈ B1 then 1 else 0) + (if st ∈ B2 then 1 else 0)) :=
            Nat.add_le_add_left (Nat.add_le_add hD1 hD2) (Set.ncard (Astar st))
        _ = Set.ncard (Astar st) + (if st ∈ B1 then 1 else 0) + (if st ∈ B2 then 1 else 0) := by omega
    have hsum_le :
        Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => Set.ncard (Afull st)) ≤
          Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => Set.ncard (Astar st)) + B1.card + B2.card := by
      have h1 := Finset.sum_le_sum hdiff_le
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have hsumB1 : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => if st ∈ B1 then (1 : ℕ) else 0) = B1.card := by
        rw [Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.filter_subset (fun (st : Prod (Fin m) (Fin m)) => a ^ 2 * ZMod.inv p (u st.2) = b) S),
            Finset.sum_const, smul_eq_mul, mul_one]
      have hsumB2 : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => if st ∈ B2 then (1 : ℕ) else 0) = B2.card := by
        rw [Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.filter_subset (fun (st : Prod (Fin m) (Fin m)) => a ^ 2 * ZMod.inv p (u st.1) = b) S),
            Finset.sum_const, smul_eq_mul, mul_one]
      rw [hsumB1, hsumB2] at h1
      exact h1
    change Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => Set.ncard (Afull st)) ≤
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => Set.ncard (Astar st)) + 2
    omega

/-- For m ≥ 2, a prime p, patch heights avoiding 3-way P* + Z linear forms, and a ≠ 0, both
cross-component modular sums ∑_{s + t ≡ h mod m} R_{P_s*, Z_t}(a, b) and ∑_{s + t ≡ h mod m} R_{Z_s,
P_t*}(a, b) are at most 2. -/
theorem patchedClass_cross_pz_le_two :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → ∀ (t₀ : ZMod p), ∀ (z : Fin m → Fin m →
      ZMod p), (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (s₂ : Fin m), ∀ (t₂ : Fin m),
      ∀ (s₃ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₃ : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (t₀ + (Fin.val s₂ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ + (ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ +
      (ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p)) →
      ∀ (a : ZMod p), a ≠ (0 : ZMod p) → ∀ (b : ZMod p), ∀ (h : ZMod m),
      Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedParabolaPart m p t₀ (Prod.fst st) ∧
      Prod.snd r ∈ patchedZeroPart m p z (Prod.snd st) ∧ Prod.fst r + Prod.snd r = Prod.mk a b))) ≤ 2 ∧
      Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedZeroPart m p z (Prod.fst st) ∧ Prod.snd r ∈ patchedParabolaPart m p t₀
      (Prod.snd st) ∧ Prod.fst r + Prod.snd r = Prod.mk a b))) ≤ 2 := by
  intro m hm p hp t₀ z hno3pz a ha b h
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  set S : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => ((st.1.val + st.2.val : ℕ) : ZMod m) = h)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  -- Prove the P* + Z bound ≤ 2 by ruling out 3 distinct contributing pairs (s, t) ∈ S.
  have hPZ_le2 :
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b))) ≤ 2 := by
    set Hit : Finset (Prod (Fin m) (Fin m)) :=
      Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
        ∃ (r : Fin m), r ≠ st.2 ∧ a ^ 2 * ZMod.inv p (u st.1) + patchHeight m p z st.2 r = b) S
    have hterm_le : ∀ st ∈ S,
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b)) ≤
        if st ∈ Hit then 1 else 0 := by
      intro st hst
      by_cases hmem : st ∈ Hit
      · rw [ite_eq_left hmem]
        set sing : Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
          {Prod.mk (Prod.mk a (a ^ 2 * ZMod.inv p (u st.1))) (Prod.mk 0 (b - a ^ 2 * ZMod.inv p (u st.1)))}
        have hsub1 : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
            r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b) ⊆ sing := by
          intro r ⟨⟨hx1nz, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
          have hx1 : r.1.1 = a := by
            have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum
            rw [hx2, add_zero] at h1; exact h1
          have hy1' : r.1.2 = a ^ 2 * ZMod.inv p (u st.1) := by rw [hy1, hx1]
          have hy2' : r.2.2 = b - a ^ 2 * ZMod.inv p (u st.1) := by
            have h2 : r.1.2 + r.2.2 = b := congrArg Prod.snd hsum
            rw [hy1'] at h2; exact eq_sub_of_add_eq' h2
          exact Prod.ext (Prod.ext hx1 hy1') (Prod.ext hx2 hy2')
        exact le_trans (Set.ncard_le_ncard hsub1 (Set.toFinite sing)) (by rw [Set.ncard_singleton])
      · rw [ite_eq_right hmem]
        have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
            r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b) = ∅ := by
          ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hx1nz, hy1⟩, ⟨hx2, r0, hr0, hy2⟩, hsum⟩
          have hx1 : r.1.1 = a := by
            have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum
            rw [hx2, add_zero] at h1; exact h1
          have h2 : a ^ 2 * ZMod.inv p (u st.1) + patchHeight m p z st.2 r0 = b := by
            have hsnd : r.1.2 + r.2.2 = b := congrArg Prod.snd hsum
            rw [hy1, hx1, hy2] at hsnd; exact hsnd
          exact hmem (Finset.mem_filter.mpr ⟨hst, r0, hr0, h2⟩)
        rw [hemp, Set.ncard_empty]
    have hHit_le2 : Hit.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ Hit.card := by omega
      rcases Finset.card_pos.mp (by omega : 0 < Hit.card) with ⟨p1, hp1⟩
      have h2_pos : 0 < (Hit.erase p1).card := by rw [Finset.card_erase_of_mem hp1]; omega
      rcases Finset.card_pos.mp h2_pos with ⟨p2, hp2e⟩
      have hp2_ne1 : p2 ≠ p1 := (Finset.mem_erase.mp hp2e).1
      have hp2 : p2 ∈ Hit := (Finset.mem_erase.mp hp2e).2
      have h3_pos : 0 < ((Hit.erase p1).erase p2).card := by
        rw [Finset.card_erase_of_mem hp2e, Finset.card_erase_of_mem hp1]; omega
      rcases Finset.card_pos.mp h3_pos with ⟨p3, hp3e⟩
      have hp3_ne2 : p3 ≠ p2 := (Finset.mem_erase.mp hp3e).1
      have hp3_ne1 : p3 ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3e).2).1
      have hp3 : p3 ∈ Hit := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3e).2).2
      have hmod : ∀ q ∈ Hit, ((q.1.val + q.2.val : ℕ) : ZMod m) = h :=
        fun (q : Prod (Fin m) (Fin m)) (hq : q ∈ Hit) => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hfst_ne : ∀ (q1 q2 : Prod (Fin m) (Fin m)), q1 ∈ Hit → q2 ∈ Hit → q1 ≠ q2 → q1.1 ≠ q2.1 := by
        intro q1 q2 hq1 hq2 hne h1eq
        have hm_ne0 : NeZero m := ⟨by omega⟩
        have h2eq : q1.2 = q2.2 := by
          have e1 : (q1.1.val : ZMod m) + (q1.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hmod q1 hq1
          have e2 : (q2.1.val : ZMod m) + (q2.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hmod q2 hq2
          rw [h1eq] at e1
          have hcast := add_left_cancel (e1.trans e2.symm)
          apply Fin.ext
          rw [← ZMod.val_natCast_of_lt q1.2.isLt, ← ZMod.val_natCast_of_lt q2.2.isLt, hcast]
        exact hne (Prod.ext h1eq h2eq)
      rcases (Finset.mem_filter.mp hp1).2 with ⟨r1, hr1, heq1⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨r2, hr2, heq2⟩
      rcases (Finset.mem_filter.mp hp3).2 with ⟨r3, hr3, heq3⟩
      have hw1 : patchHeight m p z p1.2 r1 = b - a ^ 2 * ZMod.inv p (u p1.1) := eq_sub_of_add_eq' heq1
      have hw2 : patchHeight m p z p2.2 r2 = b - a ^ 2 * ZMod.inv p (u p2.1) := eq_sub_of_add_eq' heq2
      have hw3 : patchHeight m p z p3.2 r3 = b - a ^ 2 * ZMod.inv p (u p3.1) := eq_sub_of_add_eq' heq3
      have hlin0 :
          (ZMod.inv p (u p2.1) - ZMod.inv p (u p3.1)) * patchHeight m p z p1.2 r1 +
          (ZMod.inv p (u p3.1) - ZMod.inv p (u p1.1)) * patchHeight m p z p2.2 r2 +
          (ZMod.inv p (u p1.1) - ZMod.inv p (u p2.1)) * patchHeight m p z p3.2 r3 = 0 := by
        rw [hw1, hw2, hw3]; ring
      exact hno3pz h p1.1 p1.2 p2.1 p2.2 p3.1 p3.2 r1 r2 r3
        (hmod p1 hp1) (hmod p2 hp2) (hmod p3 hp3)
        (hfst_ne p1 p2 hp1 hp2 hp2_ne1.symm)
        (hfst_ne p1 p3 hp1 hp3 hp3_ne1.symm)
        (hfst_ne p2 p3 hp2 hp3 hp3_ne2.symm)
        hr1 hr2 hr3 hlin0
    calc Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
            Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
              r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b)))
        ≤ Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => if st ∈ Hit then (1 : ℕ) else 0) := Finset.sum_le_sum hterm_le
      _ = Hit.card := by
          rw [Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset (fun (st : Prod (Fin m) (Fin m)) =>
                ∃ (r : Fin m), r ≠ st.2 ∧ a ^ 2 * ZMod.inv p (u st.1) + patchHeight m p z st.2 r = b) S),
              Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 := hHit_le2
  -- Deduce Z + P* bound ≤ 2 by swapping (s, t) ↔ (t, s) and (q1, q2) ↔ (q2, q1).
  have hZP_eq_PZ :
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b))) =
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b))) := by
    apply Finset.sum_bij (fun (st : Prod (Fin m) (Fin m)) (hst : st ∈ S) => Prod.swap st)
    · intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hmod : ((st.2.val + st.1.val : ℕ) : ZMod m) = h := by rw [add_comm]; exact hst'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (Prod.swap st), hmod⟩
    · intro st1 hst1 st2 hst2 heq; exact Prod.swap_injective heq
    · intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hmod : ((st.2.val + st.1.val : ℕ) : ZMod m) = h := by rw [add_comm]; exact hst'
      exact ⟨Prod.swap st, Finset.mem_filter.mpr ⟨Finset.mem_univ (Prod.swap st), hmod⟩, Prod.swap_swap st⟩
    · intro st hst
      apply Set.ncard_congr
        (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p)))
             (hr : r ∈ Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
               r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b)) =>
          Prod.swap r)
      · intro r ⟨h1, h2, hsum⟩
        exact ⟨h2, h1, by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hsum⟩
      · intro r1 r2 hr1 hr2 heq; exact Prod.swap_injective heq
      · intro r ⟨h1, h2, hsum⟩
        exact ⟨Prod.swap r, ⟨h2, h1, by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hsum⟩, Prod.swap_swap r⟩
  exact ⟨hPZ_le2, hZP_eq_PZ ▸ hPZ_le2⟩

/-- Decomposes each patched parabola class F_s into the disjoint union of its nonzero-abscissa
parabola part and its zero-abscissa patch-point part. -/
theorem patchedClass_eq_union :
    ∀ (m : ℕ), ∀ (p : ℕ), ∀ (t₀ : ZMod p), ∀ (z : Fin m → Fin m → ZMod p),
      ∀ (s : Fin m), patchedClass m p t₀ z s = Set.union (patchedParabolaPart m p t₀ s)
      (patchedZeroPart m p z s) ∧ Disjoint (patchedParabolaPart m p t₀ s) (patchedZeroPart m p z s) :=
      by
  intro m p t₀ z s
  constructor
  · ext q
    simp only [patchedClass, patchedParabolaPart, patchedZeroPart, Set.mem_ofPred]
    apply or_congr_right
    apply and_congr_right
    intro hq1
    constructor
    · rintro (⟨t, hlt, hq2⟩ | ⟨t, hgt, hq2⟩)
      · exact ⟨t, fun (heq : t = s) => by subst heq; omega, by rw [(patchHeight_cases m p z s t).1 hlt]; exact hq2⟩
      · exact ⟨t, fun (heq : t = s) => by subst heq; omega, by rw [(patchHeight_cases m p z s t).2.1 hgt]; exact hq2⟩
    · rintro ⟨r, hrne, hq2⟩
      rcases lt_trichotomy s.val r.val with hlt | heq | hgt
      · left; exact ⟨r, hlt, by rw [← (patchHeight_cases m p z s r).1 hlt]; exact hq2⟩
      · exact absurd (Fin.ext heq.symm) hrne
      · right; exact ⟨r, hgt, by rw [← (patchHeight_cases m p z s r).2.1 hgt]; exact hq2⟩
  · rw [Set.disjoint_left]
    intro q hP hZ
    exact hP.1 hZ.1

/-- For m ≥ 2, an odd prime p, nonzero slopes t₀ + s, and any patch table z, every affine line α x +
β y = γ in (ZMod p)² intersects the union of the patched parabola classes F_s in at most m(m + 1)
points. -/
theorem patchedClass_affine_line_le :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p)) → ∀ (z : Fin m → Fin m → ZMod p), ∀ (α : ZMod p),
      ∀ (β : ZMod p), ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p)) →
      Set.ncard (Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => α * Prod.fst q + β * Prod.snd q = γ ∧
      (∃ (s : Fin m), q ∈ patchedClass m p t₀ z s))) ≤ m * (m + 1) := by
  intro m hm p hp hp2 t₀ hu_nz z α β γ hαβ
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  set Hit : Set (Prod (ZMod p) (ZMod p)) :=
    Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => α * q.1 + β * q.2 = γ ∧ ∃ (s : Fin m), q ∈ patchedClass m p t₀ z s)
  have hncard_iUnion_le : ∀ (A : Fin m → Set (Prod (ZMod p) (ZMod p))) (k : ℕ),
      (∀ (s : Fin m), Set.ncard (A s) ≤ k) → Set.ncard (⋃ (s : Fin m), A s) ≤ m * k := by
    intro A k hk
    have hbi : (⋃ (s : Fin m), A s) =
        ((Finset.univ : Finset (Fin m)).biUnion (fun (s : Fin m) => (Set.toFinite (A s)).toFinset) : Set (Prod (ZMod p) (ZMod p))) := by
      ext q; simp
    rw [hbi, Set.ncard_coe_finset]
    calc ((Finset.univ : Finset (Fin m)).biUnion (fun (s : Fin m) => (Set.toFinite (A s)).toFinset)).card
        ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun (s : Fin m) => ((Set.toFinite (A s)).toFinset).card) :=
          Finset.card_biUnion_le
      _ ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun (s : Fin m) => k) := by
          apply Finset.sum_le_sum
          intro s hs
          have hc : ((Set.toFinite (A s)).toFinset).card = Set.ncard (A s) := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          rw [hc]
          exact hk s
      _ = m * k := by simp
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := hαβ.resolve_right (fun (h : β ≠ 0) => h hβ)
    by_cases hγ : γ = 0
    · -- Vertical line x = 0 meets only patchedZeroPart.
      have hsub : Hit ⊆ ⋃ (s : Fin m), patchedZeroPart m p z s := by
        intro q ⟨hlin, s, hqs⟩
        have hq1 : q.1 = 0 := by
          rw [hβ, zero_mul, add_zero, hγ] at hlin
          exact (mul_eq_zero.mp hlin).resolve_left hα
        rw [(patchedClass_eq_union m p t₀ z s).1] at hqs
        rcases hqs with hP | hZ
        · exact absurd hq1 hP.1
        · exact Set.mem_iUnion.mpr ⟨s, hZ⟩
      have hZ_le : ∀ (s : Fin m), Set.ncard (patchedZeroPart m p z s) ≤ m := by
        intro s
        set f : Fin m → Prod (ZMod p) (ZMod p) := fun (r : Fin m) => Prod.mk (0 : ZMod p) (patchHeight m p z s r)
        have hsub_im : patchedZeroPart m p z s ⊆ Set.range f := by
          intro q ⟨hq1, r, hrne, hq2⟩
          exact ⟨r, Prod.ext hq1.symm hq2.symm⟩
        calc Set.ncard (patchedZeroPart m p z s)
            ≤ Set.ncard (Set.range f) := Set.ncard_le_ncard hsub_im (Set.toFinite (Set.range f))
          _ ≤ Set.ncard (Set.univ : Set (Fin m)) := by
              rw [← Set.image_univ]
              exact Set.ncard_image_le (Set.toFinite (Set.univ : Set (Fin m)))
          _ = m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      calc Set.ncard Hit
          ≤ Set.ncard (⋃ (s : Fin m), patchedZeroPart m p z s) :=
            Set.ncard_le_ncard hsub (Set.toFinite (⋃ (s : Fin m), patchedZeroPart m p z s))
        _ ≤ m * m := hncard_iUnion_le (fun (s : Fin m) => patchedZeroPart m p z s) m hZ_le
        _ ≤ m * (m + 1) := Nat.mul_le_mul_left m (Nat.le_succ m)
    · -- Vertical line x = γ α⁻¹ ≠ 0 meets each parabola part in at most 1 point.
      have hx0 : γ * α⁻¹ ≠ 0 := mul_ne_zero hγ (inv_ne_zero hα)
      set Sing : Fin m → Set (Prod (ZMod p) (ZMod p)) :=
        fun (s : Fin m) => ({Prod.mk (γ * α⁻¹) ((γ * α⁻¹) ^ 2 * ZMod.inv p (u s))} : Set (Prod (ZMod p) (ZMod p)))
      have hsub : Hit ⊆ ⋃ (s : Fin m), Sing s := by
        intro q ⟨hlin, s, hqs⟩
        have hq1 : q.1 = γ * α⁻¹ := by
          rw [hβ, zero_mul, add_zero] at hlin
          have h1 : α * q.1 * α⁻¹ = γ * α⁻¹ := congrArg (fun (w : ZMod p) => w * α⁻¹) hlin
          have h2 : α * q.1 * α⁻¹ = q.1 := by field_simp [hα]
          rw [← h2]; exact h1
        rw [(patchedClass_eq_union m p t₀ z s).1] at hqs
        rcases hqs with hP | hZ
        · exact Set.mem_iUnion.mpr ⟨s, Prod.ext hq1 (by rw [hP.2, hq1])⟩
        · exact absurd (hq1.symm.trans hZ.1) hx0
      calc Set.ncard Hit
          ≤ Set.ncard (⋃ (s : Fin m), Sing s) := Set.ncard_le_ncard hsub (Set.toFinite (⋃ (s : Fin m), Sing s))
        _ ≤ m * 1 := hncard_iUnion_le Sing 1 (fun (s : Fin m) => by rw [Set.ncard_singleton])
        _ ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
  · -- Non-vertical line β ≠ 0: at most 1 point with x = 0 and at most 2 points on each P_s*.
    set HitP : Fin m → Set (Prod (ZMod p) (ZMod p)) :=
      fun (s : Fin m) => Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => α * q.1 + β * q.2 = γ ∧ q ∈ patchedParabolaPart m p t₀ s)
    set HitZ : Set (Prod (ZMod p) (ZMod p)) :=
      Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => α * q.1 + β * q.2 = γ ∧ q.1 = 0)
    have hsub : Hit ⊆ HitZ ∪ ⋃ (s : Fin m), HitP s := by
      intro q ⟨hlin, s, hqs⟩
      rw [(patchedClass_eq_union m p t₀ z s).1] at hqs
      rcases hqs with hP | hZ
      · right; exact Set.mem_iUnion.mpr ⟨s, hlin, hP⟩
      · left; exact ⟨hlin, hZ.1⟩
    have hZ_le1 : Set.ncard HitZ ≤ 1 := by
      have hsub1 : HitZ ⊆ ({Prod.mk (0 : ZMod p) (γ * β⁻¹)} : Set (Prod (ZMod p) (ZMod p))) := by
        intro q ⟨hlin, hq1⟩
        rw [hq1, mul_zero, zero_add] at hlin
        have hq2 : q.2 = γ * β⁻¹ := by
          have h1 : β * q.2 * β⁻¹ = γ * β⁻¹ := congrArg (fun (w : ZMod p) => w * β⁻¹) hlin
          have h2 : β * q.2 * β⁻¹ = q.2 := by field_simp [hβ]
          rw [← h2]; exact h1
        exact Prod.ext hq1 hq2
      calc Set.ncard HitZ
          ≤ Set.ncard ({Prod.mk (0 : ZMod p) (γ * β⁻¹)} : Set (Prod (ZMod p) (ZMod p))) :=
            Set.ncard_le_ncard hsub1 (Set.toFinite ({Prod.mk (0 : ZMod p) (γ * β⁻¹)} : Set (Prod (ZMod p) (ZMod p))))
        _ = 1 := Set.ncard_singleton (Prod.mk (0 : ZMod p) (γ * β⁻¹))
    have hP_le2 : ∀ (s : Fin m), Set.ncard (HitP s) ≤ 2 := by
      intro s
      set d : ZMod p := (α * β⁻¹ * u s) ^ 2 + 4 * γ * β⁻¹ * u s
      set phi : Prod (ZMod p) (ZMod p) → ZMod p := fun (q : Prod (ZMod p) (ZMod p)) => 2 * q.1 + α * β⁻¹ * u s
      have hinj : Set.InjOn phi (HitP s) := by
        intro q1 hq1 q2 hq2 heq
        have h2nz := zmod_two_ne_zero_of_odd_prime p hp hp2
        have h2x : (2 : ZMod p) * q1.1 = (2 : ZMod p) * q2.1 := add_right_cancel heq
        have hfst : q1.1 = q2.1 := mul_left_cancel₀ h2nz h2x
        exact Prod.ext hfst (by rw [hq1.2.2, hq2.2.2, hfst])
      have hmaps : Set.MapsTo phi (HitP s) (Set.ofPred (fun (t : ZMod p) => t ^ 2 = d)) := by
        intro q ⟨hlin, hq1nz, hq2⟩
        show (2 * q.1 + α * β⁻¹ * u s) ^ 2 = (α * β⁻¹ * u s) ^ 2 + 4 * γ * β⁻¹ * u s
        have hus : u s ≠ 0 := hu_nz s
        have hq2' : q.2 = q.1 ^ 2 * (u s)⁻¹ := hq2
        have hsub0 : α * q.1 + β * (q.1 ^ 2 * (u s)⁻¹) - γ = 0 := by rw [← hq2', hlin, sub_self]
        have hmul0 : 4 * u s * β⁻¹ * (α * q.1 + β * (q.1 ^ 2 * (u s)⁻¹) - γ) = 0 := by rw [hsub0, mul_zero]
        have hid : 4 * u s * β⁻¹ * (α * q.1 + β * (q.1 ^ 2 * (u s)⁻¹) - γ) =
            (2 * q.1 + α * β⁻¹ * u s) ^ 2 - ((α * β⁻¹ * u s) ^ 2 + 4 * γ * β⁻¹ * u s) := by
          field_simp [hβ, hus]; ring
        rw [hid] at hmul0
        exact sub_eq_zero.mp hmul0
      have hcard_im : Set.ncard (HitP s) = Set.ncard (phi '' HitP s) := by
        apply Set.ncard_congr (fun (q : Prod (ZMod p) (ZMod p)) (hq : q ∈ HitP s) => phi q)
        · intro q hq; exact ⟨q, hq, rfl⟩
        · intro q1 q2 hq1 hq2 heq; exact hinj hq1 hq2 heq
        · intro t ⟨q, hq, hqt⟩; exact ⟨q, hq, hqt⟩
      have hsub_sq : phi '' HitP s ⊆ Set.ofPred (fun (t : ZMod p) => t ^ 2 = d) := by
        rintro t ⟨q, hq, rfl⟩
        exact hmaps hq
      have hle_im : Set.ncard (HitP s) ≤ Set.ncard (Set.ofPred (fun (t : ZMod p) => t ^ 2 = d)) := by
        rw [hcard_im]
        exact Set.ncard_le_ncard hsub_sq (Set.toFinite (Set.ofPred (fun (t : ZMod p) => t ^ 2 = d)))
      exact le_trans hle_im (zmod_square_root_card_le_two p hp d)
    calc Set.ncard Hit
        ≤ Set.ncard (HitZ ∪ ⋃ (s : Fin m), HitP s) :=
          Set.ncard_le_ncard hsub (Set.toFinite (HitZ ∪ ⋃ (s : Fin m), HitP s))
      _ ≤ Set.ncard HitZ + Set.ncard (⋃ (s : Fin m), HitP s) :=
          Set.ncard_union_le HitZ (⋃ (s : Fin m), HitP s)
      _ ≤ 1 + m * 2 := Nat.add_le_add hZ_le1 (hncard_iUnion_le HitP 2 hP_le2)
      _ ≤ m * (m + 1) := by nlinarith

/-- For m ≥ 2, a prime p > m, nonzero slopes t₀ + s, and distinct patch heights, every patched class
F_s has exact cardinality p + m - 2 and the classes F_s are pairwise disjoint. -/
theorem patchedClass_ncard_and_disjoint :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → m < p → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p)) → ∀ (z : Fin m → Fin m → ZMod p), (∀ (s₁ : Fin m),
      ∀ (r₁ : Fin m), ∀ (s₂ : Fin m), ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) →
      patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) →
      (∀ (s : Fin m), Set.ncard (patchedClass m p t₀ z s) = p + m - 2) ∧ (∀ (s : Fin m),
      ∀ (t : Fin m), s ≠ t → ∀ (q : Prod (ZMod p) (ZMod p)), ¬ (q ∈ patchedClass m p t₀ z s ∧
      q ∈ patchedClass m p t₀ z t)) := by
  intro m hm p hp hm_lt t₀ hu_nz z hdist
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hp_ge2 : 2 ≤ p := hp.two_le
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  have hu_inj : Function.Injective u := by
    intro s1 s2 heq
    have hcast : (s1.val : ZMod p) = (s2.val : ZMod p) := add_left_cancel heq
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt (lt_trans s1.isLt hm_lt),
        ← ZMod.val_natCast_of_lt (lt_trans s2.isLt hm_lt), hcast]
  constructor
  · intro s
    have hdecomp := patchedClass_eq_union m p t₀ z s
    rw [hdecomp.1]
    change Set.ncard (patchedParabolaPart m p t₀ s ∪ patchedZeroPart m p z s) = p + m - 2
    rw [Set.ncard_union_eq hdecomp.2
        (Set.toFinite (patchedParabolaPart m p t₀ s)) (Set.toFinite (patchedZeroPart m p z s))]
    -- Nonzero parabola part has size p - 1.
    have hP_card : Set.ncard (patchedParabolaPart m p t₀ s) = p - 1 := by
      have hbij : Set.ncard (patchedParabolaPart m p t₀ s) = Set.ncard ({x : ZMod p | x ≠ 0}) := by
        apply Set.ncard_congr (fun (q : Prod (ZMod p) (ZMod p)) (hq : q ∈ patchedParabolaPart m p t₀ s) => q.1)
        · intro q hq; exact hq.1
        · intro q1 q2 hq1 hq2 hfst
          exact Prod.ext hfst (by rw [hq1.2, hq2.2, hfst])
        · intro x hx
          exact ⟨Prod.mk x (x ^ 2 * ZMod.inv p (u s)), ⟨hx, rfl⟩, rfl⟩
      rw [hbij]
      have hset : ({x : ZMod p | x ≠ 0} : Set (ZMod p)) = Set.univ \ ({0} : Set (ZMod p)) := by
        ext x; simp
      rw [hset, Set.ncard_sdiff (Set.subset_univ ({0} : Set (ZMod p))) (Set.toFinite ({0} : Set (ZMod p))),
          Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card p, Set.ncard_singleton]
    -- Patch-point part has size m - 1 by distinctness of patchHeight.
    have hZ_card : Set.ncard (patchedZeroPart m p z s) = m - 1 := by
      have hbij : Set.ncard ({r : Fin m | r ≠ s}) = Set.ncard (patchedZeroPart m p z s) := by
        apply Set.ncard_congr (fun (r : Fin m) (hr : r ∈ ({r : Fin m | r ≠ s} : Set (Fin m))) =>
          Prod.mk (0 : ZMod p) (patchHeight m p z s r))
        · intro r hr; exact ⟨rfl, r, hr, rfl⟩
        · intro r1 r2 hr1 hr2 heq
          have h2 : patchHeight m p z s r1 = patchHeight m p z s r2 := congrArg Prod.snd heq
          by_contra hne
          exact hdist s r1 s r2 hr1.symm hr2.symm (Or.inr hne) h2
        · intro q hq
          rcases hq with ⟨hq1, r, hrne, hq2⟩
          exact ⟨r, hrne, Prod.ext hq1.symm hq2.symm⟩
      rw [← hbij]
      have hset : ({r : Fin m | r ≠ s} : Set (Fin m)) = Set.univ \ ({s} : Set (Fin m)) := by
        ext r; simp
      rw [hset, Set.ncard_sdiff (Set.subset_univ ({s} : Set (Fin m))) (Set.toFinite ({s} : Set (Fin m))),
          Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin m, Set.ncard_singleton]
    rw [hP_card, hZ_card]
    omega
  · intro s t hst q ⟨hqs, hqt⟩
    rw [(patchedClass_eq_union m p t₀ z s).1] at hqs
    rw [(patchedClass_eq_union m p t₀ z t).1] at hqt
    rcases hqs with hPs | hZs
    · rcases hqt with hPt | hZt
      · have hsq_nz : q.1 ^ 2 ≠ 0 := pow_ne_zero 2 hPs.1
        have heq_y : q.1 ^ 2 * (u s)⁻¹ = q.1 ^ 2 * (u t)⁻¹ := hPs.2.symm.trans hPt.2
        exact hst (hu_inj (inv_injective (mul_left_cancel₀ hsq_nz heq_y)))
      · exact hPs.1 hZt.1
    · rcases hqt with hPt | hZt
      · exact hPt.1 hZs.1
      · rcases hZs.2 with ⟨r1, hr1, hy1⟩
        rcases hZt.2 with ⟨r2, hr2, hy2⟩
        exact hdist s r1 t r2 hr1.symm hr2.symm (Or.inl hst) (hy1.symm.trans hy2)

/-- For m ≥ 2, a prime p, slopes t₀ + s with nonzero values and nonzero pairwise sums, and distinct
patch heights, the modular sum ∑_{s + t ≡ h mod m} R_{F_s, F_t}(0, 0) differs from m by at most 2.
-/
theorem patchedClass_sum_zero_zero_bound :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p)) → (∀ (s : Fin m),
      ∀ (t : Fin m), (t₀ + (Fin.val s : ZMod p)) + (t₀ + (Fin.val t : ZMod p)) ≠ (0 : ZMod p)) →
      ∀ (z : Fin m → Fin m → ZMod p), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) →
      patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) →
      ∀ (h : ZMod m), abs (((Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p t₀ z (Prod.fst st) ∧ Prod.snd r ∈ patchedClass m p t₀ z
      (Prod.snd st) ∧ Prod.fst r + Prod.snd r = Prod.mk (0 : ZMod p) (0 : ZMod p)))) : ℕ) : ℝ) -
      (m : ℝ)) ≤ (2 : ℝ) := by
  intro m hm p hp t₀ hu_nz hu_sum_nz z hdist h
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hm_ne0 : NeZero m := ⟨by omega⟩
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  set S : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => ((st.1.val + st.2.val : ℕ) : ZMod m) = h)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  -- Evaluate R_{F_s, F_t}(0, 0): 0 when s = t and 1 when s ≠ t.
  have hrep_00 : ∀ (s t : Fin m),
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedClass m p t₀ z s ∧ r.2 ∈ patchedClass m p t₀ z t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p))) =
      if s = t then 0 else 1 := by
    intro s t
    have hs := patchedClass_eq_union m p t₀ z s
    have ht := patchedClass_eq_union m p t₀ z t
    rw [hs.1, ht.1, repCount_union_decomp p hp
      (patchedParabolaPart m p t₀ s) (patchedZeroPart m p z s)
      (patchedParabolaPart m p t₀ t) (patchedZeroPart m p z t) hs.2 ht.2 0 0]
    have hPP : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedParabolaPart m p t₀ s ∧ r.2 ∈ patchedParabolaPart m p t₀ t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p))) = 0 := by
      have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ s ∧ r.2 ∈ patchedParabolaPart m p t₀ t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p)) = ∅ := by
        ext r
        simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum
        have h2 : r.1.2 + r.2.2 = 0 := congrArg Prod.snd hsum
        have hneg : r.2.1 = -r.1.1 := eq_neg_of_add_eq_zero_right h1
        rw [hy1, hy2, hneg, neg_sq] at h2
        have hfac : r.1.1 ^ 2 * ((u s)⁻¹ + (u t)⁻¹) = 0 := by
          change r.1.1 ^ 2 * (u s)⁻¹ + r.1.1 ^ 2 * (u t)⁻¹ = 0 at h2
          linear_combination h2
        have hinv_add : (u s)⁻¹ + (u t)⁻¹ = 0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hx1)
        have hmul : u s * u t * ((u s)⁻¹ + (u t)⁻¹) = 0 := by rw [hinv_add, mul_zero]
        have hid : u s * u t * ((u s)⁻¹ + (u t)⁻¹) = u s + u t := by
          have hus : u s ≠ 0 := hu_nz s
          have hut : u t ≠ 0 := hu_nz t
          field_simp [hus, hut]; ring
        rw [hid] at hmul
        exact hu_sum_nz s t hmul
      rw [hemp, Set.ncard_empty]
    have hPZ : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedParabolaPart m p t₀ s ∧ r.2 ∈ patchedZeroPart m p z t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p))) = 0 := by
      have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ s ∧ r.2 ∈ patchedZeroPart m p z t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p)) = ∅ := by
        ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum
        rw [hx2, add_zero] at h1; exact hx1 h1
      rw [hemp, Set.ncard_empty]
    have hZP : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedZeroPart m p z s ∧ r.2 ∈ patchedParabolaPart m p t₀ t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p))) = 0 := by
      have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z s ∧ r.2 ∈ patchedParabolaPart m p t₀ t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p)) = ∅ := by
        ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum
        rw [hx1, zero_add] at h1; exact hx2 h1
      rw [hemp, Set.ncard_empty]
    have hZZ : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedZeroPart m p z s ∧ r.2 ∈ patchedZeroPart m p z t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p))) =
        if s = t then 0 else 1 := by
      by_cases hst : s = t
      · rw [ite_eq_left hst]
        subst hst
        have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
            r.1 ∈ patchedZeroPart m p z s ∧ r.2 ∈ patchedZeroPart m p z s ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p)) = ∅ := by
          ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hx1, r1, hr1, hy1⟩, ⟨hx2, r2, hr2, hy2⟩, hsum⟩
          have h2 : r.1.2 + r.2.2 = 0 := congrArg Prod.snd hsum
          rw [hy1, hy2] at h2
          have hswap := (patchHeight_cases m p z s r2).2.2 hr2.symm
          have heq : patchHeight m p z s r1 = patchHeight m p z r2 s := by
            rw [hswap]; exact eq_neg_of_add_eq_zero_left h2
          have hpair : ¬ (s ≠ r2 ∨ r1 ≠ s) := fun (hdiff : s ≠ r2 ∨ r1 ≠ s) => hdist s r1 r2 s hr1.symm hr2 hdiff heq
          exact (not_or.mp hpair).2 hr1
        rw [hemp, Set.ncard_empty]
      · rw [ite_eq_right hst]
        set p0 : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p)) :=
          Prod.mk (Prod.mk 0 (patchHeight m p z s t)) (Prod.mk 0 (patchHeight m p z t s))
        have hsing : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
            r.1 ∈ patchedZeroPart m p z s ∧ r.2 ∈ patchedZeroPart m p z t ∧ r.1 + r.2 = Prod.mk (0 : ZMod p) (0 : ZMod p)) = {p0} := by
          ext r
          simp only [Set.mem_ofPred, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨hx1, r1, hr1, hy1⟩, ⟨hx2, r2, hr2, hy2⟩, hsum⟩
            have h2 : r.1.2 + r.2.2 = 0 := congrArg Prod.snd hsum
            rw [hy1, hy2] at h2
            have hswap := (patchHeight_cases m p z t r2).2.2 hr2.symm
            have heq : patchHeight m p z s r1 = patchHeight m p z r2 t := by
              rw [hswap]; exact eq_neg_of_add_eq_zero_left h2
            have hsame : s = r2 ∧ r1 = t := by
              by_contra hnot
              have hdiff : s ≠ r2 ∨ r1 ≠ t := by
                by_cases h1 : s = r2
                · right; intro h2'; exact hnot ⟨h1, h2'⟩
                · left; exact h1
              exact hdist s r1 r2 t hr1.symm hr2 hdiff heq
            exact Prod.ext (Prod.ext hx1 (by rw [hy1, hsame.2])) (Prod.ext hx2 (by rw [hy2, ← hsame.1]))
          · rintro rfl
            have hsum0 : p0.1 + p0.2 = Prod.mk (0 : ZMod p) (0 : ZMod p) := by
              apply Prod.ext
              · change (0 : ZMod p) + 0 = 0; simp
              · change patchHeight m p z s t + patchHeight m p z t s = 0
                rw [(patchHeight_cases m p z s t).2.2 hst, add_neg_cancel]
            exact ⟨⟨rfl, t, Ne.symm hst, rfl⟩, ⟨rfl, s, hst, rfl⟩, hsum0⟩
        rw [hsing, Set.ncard_singleton]
    rw [hPP, hPZ, hZP, hZZ]
    omega
  -- At most 2 pairs in S lie on the diagonal s = t.
  have hS_card : S.card = m := by
    have hbij : (Finset.univ : Finset (Fin m)).card = S.card := by
      apply Finset.card_bij (fun (s : Fin m) (hs : s ∈ (Finset.univ : Finset (Fin m))) =>
        Prod.mk s (Fin.mk (ZMod.val (h - (s.val : ZMod m))) (ZMod.val_lt (h - (s.val : ZMod m)))))
      · intro s hs
        have hmod : ((s.val + ZMod.val (h - (s.val : ZMod m)) : ℕ) : ZMod m) = h := by
          simp only [Nat.cast_add, ZMod.natCast_zmod_val]; ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ (Prod.mk s (Fin.mk (ZMod.val (h - (s.val : ZMod m))) (ZMod.val_lt (h - (s.val : ZMod m))))), hmod⟩
      · intro s1 hs1 s2 hs2 heq; exact congrArg Prod.fst heq
      · intro st hst
        have hst' := (Finset.mem_filter.mp hst).2
        have ht_eq : Fin.mk (ZMod.val (h - (st.1.val : ZMod m))) (ZMod.val_lt (h - (st.1.val : ZMod m))) = st.2 := by
          have ht_cast : (st.2.val : ZMod m) = h - (st.1.val : ZMod m) := by
            have hsum : (st.1.val : ZMod m) + (st.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hst'
            exact eq_sub_of_add_eq' hsum
          apply Fin.ext
          dsimp only
          rw [← ht_cast, ZMod.val_natCast_of_lt st.2.isLt]
        exact ⟨st.1, Finset.mem_univ st.1, Prod.ext rfl ht_eq⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  set Diag : Finset (Prod (Fin m) (Fin m)) := Finset.filter (fun (st : Prod (Fin m) (Fin m)) => st.1 = st.2) S
  have hDiag_le2 : Diag.card ≤ 2 := by
    set h₀ : ℕ := ZMod.val h
    have hsub : Diag.image (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val) ⊆ ({h₀, h₀ + m} : Finset ℕ) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨st, hst, rfl⟩
      have hmod := (Finset.mem_filter.mp (Finset.mem_filter.mp hst).1).2
      have hval : (st.1.val + st.2.val) % m = h₀ := by
        have hv' := congrArg ZMod.val hmod; rw [ZMod.val_natCast] at hv'; exact hv'
      have hlt : st.1.val + st.2.val < 2 * m := by have h1 := st.1.isLt; have h2 := st.2.isLt; omega
      have hdiv := Nat.div_add_mod (st.1.val + st.2.val) m
      have hq_lt : (st.1.val + st.2.val) / m < 2 :=
        Nat.div_lt_of_lt_mul (show st.1.val + st.2.val < m * 2 by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hq_cases : (st.1.val + st.2.val) / m = 0 ∨ (st.1.val + st.2.val) / m = 1 := by
        generalize (st.1.val + st.2.val) / m = k at hq_lt
        omega
      rcases hq_cases with hq0 | hq1
      · left; rw [hq0, mul_zero, zero_add, hval] at hdiv; exact hdiv.symm
      · right; rw [hq1, mul_one, hval] at hdiv; omega
    have hinj : Set.InjOn (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val) (Diag : Set (Prod (Fin m) (Fin m))) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      have h1 : p1.1 = p1.2 := (Finset.mem_filter.mp hp1).2
      have h2 : p2.1 = p2.2 := (Finset.mem_filter.mp hp2).2
      have hv1 : p1.1.val = p1.2.val := congrArg Fin.val h1
      have hv2 : p2.1.val = p2.2.val := congrArg Fin.val h2
      have h12 : p1.1 = p2.1 := Fin.ext (by omega)
      exact Prod.ext h12 (by rw [← h1, ← h2, h12])
    calc Diag.card = (Diag.image (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({h₀, h₀ + m} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hsum_val :
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedClass m p t₀ z st.1 ∧ r.2 ∈ patchedClass m p t₀ z st.2 ∧ r.1 + r.2 = Prod.mk 0 0))) =
      m - Diag.card := by
    have hrew : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedClass m p t₀ z st.1 ∧ r.2 ∈ patchedClass m p t₀ z st.2 ∧ r.1 + r.2 = Prod.mk 0 0))) =
        Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => if st.1 = st.2 then 0 else 1) := by
      apply Finset.sum_congr rfl
      intro st hst; exact hrep_00 st.1 st.2
    rw [hrew]
    have hcompl : (S.filter (fun (st : Prod (Fin m) (Fin m)) => ¬ st.1 = st.2)).card + Diag.card = S.card := by
      have hsdiff : S.filter (fun (st : Prod (Fin m) (Fin m)) => ¬ st.1 = st.2) = S \ Diag := by
        ext st; simp only [Finset.mem_filter, Finset.mem_sdiff, Diag]; tauto
      rw [hsdiff]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun (st : Prod (Fin m) (Fin m)) => st.1 = st.2) S)
    have hsum_ite : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => if st.1 = st.2 then (0 : ℕ) else 1) =
        (S.filter (fun (st : Prod (Fin m) (Fin m)) => ¬ st.1 = st.2)).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_ite]
    omega
  rw [hsum_val]
  have hDiag_le_m : Diag.card ≤ m := by
    calc Diag.card ≤ S.card := Finset.card_filter_le S (fun (st : Prod (Fin m) (Fin m)) => st.1 = st.2)
      _ = m := hS_card
  have hcast : ((m - Diag.card : ℕ) : ℝ) - (m : ℝ) = -(Diag.card : ℝ) := by
    rw [Nat.cast_sub hDiag_le_m]; ring
  rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg Diag.card)]
  exact_mod_cast hDiag_le2

/-- For an odd prime p, m ≥ 2, slope progression u_s = t₀ + s with nonzero values and nonzero
pairwise sums, and patch heights satisfying the three non-degeneracy conditions of
exists_patch_heights, every fixed pair (s, s') with s + s' ≡ h (mod m) has at most 2
parabola-parabola representations and at most 6 total representations of any (a, b₀) ∈ (ZMod p)²,
exact representation count 0 when s = s' and 1 when s ≠ s' at (0, 0), and total
non-parabola-parabola representation count at most 4 across all s + s' ≡ h (mod m) whenever (a, b₀)
≠ (0, 0). -/
theorem singlePlane_patchedClass_rep_le_six :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p)) → (∀ (s : Fin m),
      ∀ (s' : Fin m), (t₀ + (Fin.val s : ZMod p)) + (t₀ + (Fin.val s' : ZMod p)) ≠ (0 : ZMod p)) →
      ∀ (z : Fin m → Fin m → ZMod p), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) →
      patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) → (∀ (h : ZMod m), ∀ (s₁ : Fin m),
      ∀ (t₁ : Fin m), ∀ (r₁ : Fin m), ∀ (r₁' : Fin m), ∀ (s₂ : Fin m), ∀ (t₂ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₂' : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → r₁ ≠ s₁ → r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ →
      ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) → ¬ ((s₁ = s₂ ∧ r₁ = r₂) ∧ (t₁ = t₂ ∧
      r₁' = r₂')) → ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      patchHeight m p z s₁ r₁ + patchHeight m p z t₁ r₁' ≠ patchHeight m p z s₂ r₂ +
      patchHeight m p z t₂ r₂') → (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (t₂ : Fin m), ∀ (s₃ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₃ : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (t₀ + (Fin.val s₂ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ + (ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ +
      (ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p)) → ∀ (a : ZMod p),
      ∀ (b₀ : ZMod p), ∀ (h : ZMod m), (∀ (s : Fin m), ∀ (s' : Fin m),
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedParabolaPart m p t₀ s ∧ Prod.snd r ∈ patchedParabolaPart m p t₀ s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 2) ∧ (∀ (s : Fin m),
      ∀ (s' : Fin m), ((Fin.val s + Fin.val s' : ℕ) : ZMod m) = h →
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p t₀ z s ∧ Prod.snd r ∈ patchedClass m p t₀ z s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 6) ∧ (a = (0 : ZMod p) ∧ b₀ = (0 : ZMod p) →
      ∀ (s : Fin m), ∀ (s' : Fin m), Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod
      (ZMod p) (ZMod p))) => Prod.fst r ∈ patchedClass m p t₀ z s ∧
      Prod.snd r ∈ patchedClass m p t₀ z s' ∧ Prod.fst r + Prod.snd r = Prod.mk a b₀)) =
      cond (decide (s = s')) (0 : ℕ) (1 : ℕ)) ∧ ((a ≠ (0 : ZMod p) ∨ b₀ ≠ (0 : ZMod p)) →
      Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p t₀ z (Prod.fst st) ∧ Prod.snd r ∈ patchedClass m p t₀ z
      (Prod.snd st) ∧ Prod.fst r + Prod.snd r = Prod.mk a b₀ ∧
      ¬ (Prod.fst r ∈ patchedParabolaPart m p t₀ (Prod.fst st) ∧
      Prod.snd r ∈ patchedParabolaPart m p t₀ (Prod.snd st))))) ≤ 4) := by
  intro m hm p hp hp2 t₀ hu_nz hu_sum_nz z hdist hno3zz hno3pz a b₀ h
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set u : Fin m → ZMod p := fun s => t₀ + (s.val : ZMod p)
  set P := patchedParabolaPart m p t₀
  set Z := patchedZeroPart m p z
  set C := patchedClass m p t₀ z
  let rep (X Y : Set (ZMod p × ZMod p)) (x y : ZMod p) :=
    Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r.1 ∈ X ∧ r.2 ∈ Y ∧ r.1 + r.2 = (x, y)
  let nonPP (s s' : Fin m) :=
    Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      r.1 ∈ C s ∧ r.2 ∈ C s' ∧ r.1 + r.2 = (a, b₀) ∧ ¬ (r.1 ∈ P s ∧ r.2 ∈ P s')
  set S : Finset (Fin m × Fin m) := Finset.univ.filter fun st => ((st.1.val + st.2.val : ℕ) : ZMod m) = h
  -- 1. Parabola-parabola representation count ≤ 2.
  have hPP_le2 : ∀ s s', (rep (P s) (P s') a b₀).ncard ≤ 2 := by
    intro s s'
    have hsub : rep (P s) (P s') a b₀ ⊆ rep (scaledParabola p (u s)) (scaledParabola p (u s')) a b₀ :=
      fun r ⟨⟨_, hy1⟩, ⟨_, hy2⟩, hs⟩ => ⟨⟨r.1.1, Prod.ext rfl hy1.symm⟩, ⟨r.2.1, Prod.ext rfl hy2.symm⟩, hs⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    dsimp only [rep] at hle
    rw [scaledParabola_rep_ncard_eq p hp (u s) (u s') (hu_nz s) (hu_nz s') (hu_sum_nz s s') a b₀] at hle
    set d := (u s' * ZMod.inv p (u s)) * ((u s + u s') * b₀ - a ^ 2)
    refine le_trans hle ?_
    by_cases hex : ∃ x₀ : ZMod p, x₀ ^ 2 = d
    · rcases hex with ⟨x₀, hx₀⟩
      calc (Set.ofPred fun x : ZMod p => x ^ 2 = d).ncard
          ≤ ({x₀, -x₀} : Set (ZMod p)).ncard := Set.ncard_le_ncard (fun x hx => sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hx₀.symm)) (Set.toFinite _)
        _ ≤ ({x₀} : Set (ZMod p)).ncard + ({-x₀} : Set (ZMod p)).ncard := Set.ncard_union_le {x₀} {-x₀}
        _ = 2 := by rw [Set.ncard_singleton, Set.ncard_singleton]
    · have hemp : Set.ofPred (fun x : ZMod p => x ^ 2 = d) = ∅ := by ext x; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]; exact fun hx => hex ⟨x, hx⟩
      rw [hemp, Set.ncard_empty]; omega
  -- Split non-PP representations into PZ + ZP + ZZ.
  have hnonPP_split : ∀ s s', (nonPP s s').ncard =
      (rep (P s) (Z s') a b₀).ncard + (rep (Z s) (P s') a b₀).ncard + (rep (Z s) (Z s') a b₀).ncard := by
    intro s s'
    have hs := patchedClass_eq_union m p t₀ z s; have hs' := patchedClass_eq_union m p t₀ z s'
    have hunion : rep (C s) (C s') a b₀ = rep (P s) (P s') a b₀ ∪ nonPP s s' := by
      ext r; simp only [rep, nonPP, Set.mem_union, Set.mem_ofPred]
      constructor
      · rintro ⟨h1, h2, h3⟩; by_cases hp' : r.1 ∈ P s ∧ r.2 ∈ P s'
        · exact Or.inl ⟨hp'.1, hp'.2, h3⟩
        · exact Or.inr ⟨h1, h2, h3, hp'⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩)
        · exact ⟨by rw [show C s = P s ∪ Z s from hs.1]; exact Or.inl h1, by rw [show C s' = P s' ∪ Z s' from hs'.1]; exact Or.inl h2, h3⟩
        · exact ⟨h1, h2, h3⟩
    have hdisj : Disjoint (rep (P s) (P s') a b₀) (nonPP s s') :=
      Set.disjoint_left.mpr fun r h1 h2 => h2.2.2.2 ⟨h1.1, h1.2.1⟩
    have hcu : (rep (C s) (C s') a b₀).ncard = (rep (P s) (P s') a b₀).ncard + (nonPP s s').ncard := by
      rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    have hdec := repCount_union_decomp p hp (P s) (Z s) (P s') (Z s') hs.2 hs'.2 a b₀
    have hA : (rep (C s) (C s') a b₀).ncard = (rep (Set.union (P s) (Z s)) (Set.union (P s') (Z s')) a b₀).ncard := by
      simp only [rep, C, P, Z, hs.1, hs'.1]
    rw [hA] at hcu; dsimp only [rep] at hcu ⊢; rw [hdec] at hcu; omega
  -- 2. Exact representation count at (0, 0).
  have h00 : a = 0 ∧ b₀ = 0 → ∀ s s', (rep (C s) (C s') a b₀).ncard = cond (decide (s = s')) 0 1 := by
    rintro ⟨ha0, hb0⟩ s s'; rw [ha0, hb0]
    have hs := patchedClass_eq_union m p t₀ z s; have hs' := patchedClass_eq_union m p t₀ z s'
    dsimp only [rep, C]; rw [hs.1, hs'.1, repCount_union_decomp p hp (P s) (Z s) (P s') (Z s') hs.2 hs'.2 0 0]
    have hPP0 : (rep (P s) (P s') 0 0).ncard = 0 := by
      have hemp : rep (P s) (P s') 0 0 = ∅ := by
        ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨_, hy2⟩, hsum⟩
        have hneg : r.2.1 = -r.1.1 := eq_neg_of_add_eq_zero_right (congrArg Prod.fst hsum)
        have h2 : r.1.2 + r.2.2 = 0 := congrArg Prod.snd hsum
        rw [hy1, hy2, hneg, neg_sq] at h2
        have hinv : (u s)⁻¹ + (u s')⁻¹ = 0 :=
          (mul_eq_zero.mp (by change r.1.1 ^ 2 * (u s)⁻¹ + r.1.1 ^ 2 * (u s')⁻¹ = 0 at h2; linear_combination h2)).resolve_left (pow_ne_zero 2 hx1)
        have hmul : u s * u s' * ((u s)⁻¹ + (u s')⁻¹) = 0 := by rw [hinv, mul_zero]
        have hid : u s * u s' * ((u s)⁻¹ + (u s')⁻¹) = u s + u s' := by
          linear_combination u s' * mul_inv_cancel₀ (hu_nz s) + u s * mul_inv_cancel₀ (hu_nz s')
        rw [hid] at hmul; exact hu_sum_nz s s' hmul
      rw [hemp, Set.ncard_empty]
    have hPZ0 : (rep (P s) (Z s') 0 0).ncard = 0 := by
      have hemp : rep (P s) (Z s') 0 0 = ∅ := by
        ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩, hsum⟩; have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum; rw [hx2, add_zero] at h1; exact hx1 h1
      rw [hemp, Set.ncard_empty]
    have hZP0 : (rep (Z s) (P s') 0 0).ncard = 0 := by
      have hemp : rep (Z s) (P s') 0 0 = ∅ := by
        ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩, hsum⟩; have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum; rw [hx1, zero_add] at h1; exact hx2 h1
      rw [hemp, Set.ncard_empty]
    have hZZ : (rep (Z s) (Z s') 0 0).ncard = cond (decide (s = s')) 0 1 := by
      by_cases hst : s = s'
      · simp only [hst, decide_true, Bool.cond_true]; subst hst
        have hemp : rep (Z s) (Z s) 0 0 = ∅ := by
          ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, r1, hr1, hy1⟩, ⟨_, r2, hr2, hy2⟩, hsum⟩
          have h2 : patchHeight m p z s r1 + patchHeight m p z s r2 = 0 := by rw [← hy1, ← hy2]; exact congrArg Prod.snd hsum
          have heq : patchHeight m p z s r1 = patchHeight m p z r2 s := by
            rw [(patchHeight_cases m p z s r2).2.2 hr2.symm]; exact eq_neg_of_add_eq_zero_left h2
          exact (not_or.mp (fun hd => hdist s r1 r2 s hr1.symm hr2 hd heq)).2 hr1
        rw [hemp, Set.ncard_empty]
      · simp only [hst, decide_false, Bool.cond_false]
        set p0 : (ZMod p × ZMod p) × (ZMod p × ZMod p) := ((0, patchHeight m p z s s'), (0, patchHeight m p z s' s))
        have hsing : rep (Z s) (Z s') 0 0 = {p0} := by
          ext r; simp only [rep, Set.mem_ofPred, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨hx1, r1, hr1, hy1⟩, ⟨hx2, r2, hr2, hy2⟩, hsum⟩
            have h2 : patchHeight m p z s r1 + patchHeight m p z s' r2 = 0 := by rw [← hy1, ← hy2]; exact congrArg Prod.snd hsum
            have heq : patchHeight m p z s r1 = patchHeight m p z r2 s' := by
              rw [(patchHeight_cases m p z s' r2).2.2 hr2.symm]; exact eq_neg_of_add_eq_zero_left h2
            have hsame : s = r2 ∧ r1 = s' := by
              by_contra hnot
              exact hdist s r1 r2 s' hr1.symm hr2 (if h1 : s = r2 then Or.inr (fun h2' => hnot ⟨h1, h2'⟩) else Or.inl h1) heq
            exact Prod.ext (Prod.ext hx1 (by rw [hy1, hsame.2])) (Prod.ext hx2 (by rw [hy2, ← hsame.1]))
          · rintro rfl
            exact ⟨⟨rfl, s', Ne.symm hst, rfl⟩, ⟨rfl, s, hst, rfl⟩,
              Prod.ext (by change (0 : ZMod p) + 0 = 0; simp) (by change patchHeight m p z s s' + patchHeight m p z s' s = 0; rw [(patchHeight_cases m p z s s').2.2 hst, add_neg_cancel])⟩
        rw [hsing, Set.ncard_singleton]
    dsimp only [rep] at hPP0 hPZ0 hZP0 hZZ; rw [hPP0, hPZ0, hZP0, hZZ]; omega
  -- 3. Non-PP sum across S is at most 4 whenever (a, b₀) ≠ (0, 0).
  have hnonPP_le4 : (a ≠ 0 ∨ b₀ ≠ 0) → S.sum (fun st => (nonPP st.1 st.2).ncard) ≤ 4 := by
    intro hab
    rw [Finset.sum_congr rfl (fun st _ => hnonPP_split st.1 st.2), Finset.sum_add_distrib, Finset.sum_add_distrib]
    by_cases ha : a = 0
    · have hb : b₀ ≠ 0 := hab.resolve_left (not_not.mpr ha)
      have hPZ0 : S.sum (fun st => (rep (P st.1) (Z st.2) a b₀).ncard) = 0 := Finset.sum_eq_zero fun st _ => by
        have hemp : rep (P st.1) (Z st.2) a b₀ = ∅ := by
          ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩, hsum⟩; have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum; rw [hx2, add_zero, ha] at h1; exact hx1 h1
        rw [hemp, Set.ncard_empty]
      have hZP0 : S.sum (fun st => (rep (Z st.1) (P st.2) a b₀).ncard) = 0 := Finset.sum_eq_zero fun st _ => by
        have hemp : rep (Z st.1) (P st.2) a b₀ = ∅ := by
          ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩, hsum⟩; have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum; rw [hx1, zero_add, ha] at h1; exact hx2 h1
        rw [hemp, Set.ncard_empty]
      set T : Finset ((Fin m × Fin m) × (Fin m × Fin m)) := Finset.univ.filter fun q =>
        ((q.1.1.val + q.2.1.val : ℕ) : ZMod m) = h ∧ q.1.2 ≠ q.1.1 ∧ q.2.2 ≠ q.2.1 ∧
        patchHeight m p z q.1.1 q.1.2 + patchHeight m p z q.2.1 q.2.2 = b₀
      have hZZ_T : S.sum (fun st => (rep (Z st.1) (Z st.2) a b₀).ncard) = T.card := by
        have hfib : ∀ st ∈ S, (rep (Z st.1) (Z st.2) a b₀).ncard = (T.filter fun q => (q.1.1, q.2.1) = st).card := by
          intro st hst; have hmod := (Finset.mem_filter.mp hst).2
          rw [← Set.ncard_coe_finset]; symm
          apply Set.ncard_congr (fun q _ => ((0, patchHeight m p z q.1.1 q.1.2), (0, patchHeight m p z q.2.1 q.2.2)))
          · intro q hq; have hq' := Finset.mem_filter.mp hq; have hT := (Finset.mem_filter.mp hq'.1).2
            have h1 : q.1.1 = st.1 := (Prod.ext_iff.mp hq'.2).1; have h2 : q.2.1 = st.2 := (Prod.ext_iff.mp hq'.2).2
            exact ⟨⟨rfl, q.1.2, by rw [← h1]; exact hT.2.1, by rw [h1]⟩, ⟨rfl, q.2.2, by rw [← h2]; exact hT.2.2.1, by rw [h2]⟩,
              Prod.ext (by simp [ha]) hT.2.2.2⟩
          · intro q1 q2 hq1 hq2 heq
            have hq1' := Finset.mem_filter.mp hq1; have hq2' := Finset.mem_filter.mp hq2
            have hT1 := (Finset.mem_filter.mp hq1'.1).2; have hT2 := (Finset.mem_filter.mp hq2'.1).2
            have hs1 := (Prod.ext_iff.mp hq1'.2).1.trans (Prod.ext_iff.mp hq2'.2).1.symm
            have ht1 := (Prod.ext_iff.mp hq1'.2).2.trans (Prod.ext_iff.mp hq2'.2).2.symm
            have hr1 : q1.1.2 = q2.1.2 := by by_contra hne; exact hdist _ _ _ _ hT1.2.1.symm hT2.2.1.symm (Or.inr hne) (congrArg (fun r => r.1.2) heq)
            have hr2 : q1.2.2 = q2.2.2 := by by_contra hne; exact hdist _ _ _ _ hT1.2.2.1.symm hT2.2.2.1.symm (Or.inr hne) (congrArg (fun r => r.2.2) heq)
            exact Prod.ext (Prod.ext hs1 hr1) (Prod.ext ht1 hr2)
          · intro r ⟨⟨hx1, r1, hr1, hy1⟩, ⟨hx2, r2, hr2, hy2⟩, hsum⟩
            have h2 : patchHeight m p z st.1 r1 + patchHeight m p z st.2 r2 = b₀ := by rw [← hy1, ← hy2]; exact congrArg Prod.snd hsum
            exact ⟨((st.1, r1), (st.2, r2)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod, hr1, hr2, h2⟩, rfl⟩,
              Prod.ext (Prod.ext hx1.symm hy1.symm) (Prod.ext hx2.symm hy2.symm)⟩
        rw [Finset.sum_congr rfl hfib]; symm
        exact Finset.card_eq_sum_card_fiberwise (f := fun q => (q.1.1, q.2.1)) (s := T) (t := S)
          fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
      have hT_le2 : T.card ≤ 2 := by
        by_contra hgt
        rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨q1, hq1⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq1]; omega : 0 < (T.erase q1).card) with ⟨q2, hq2e⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq2e, Finset.card_erase_of_mem hq1]; omega : 0 < ((T.erase q1).erase q2).card) with ⟨q3, hq3e⟩
        have ⟨hq2_ne1, hq2⟩ := Finset.mem_erase.mp hq2e
        have ⟨hq3_ne2, hq3e1⟩ := Finset.mem_erase.mp hq3e
        have ⟨hq3_ne1, hq3⟩ := Finset.mem_erase.mp hq3e1
        rcases (show ∃ q' ∈ T, q' ≠ q1 ∧ q' ≠ Prod.swap q1 from by
          by_cases h2s : q2 = Prod.swap q1
          · exact ⟨q3, hq3, hq3_ne1, fun h3s => hq3_ne2 (h3s.trans h2s.symm)⟩
          · exact ⟨q2, hq2, hq2_ne1, h2s⟩) with ⟨q2', hq2', hne_eq, hne_sw⟩
        have h1 := (Finset.mem_filter.mp hq1).2; have h2 := (Finset.mem_filter.mp hq2').2
        have hns1 : ¬ (q1.2.1 = q1.1.2 ∧ q1.2.2 = q1.1.1) := by
          rintro ⟨h1a, h1b⟩; exact hb (h1.2.2.2.symm.trans (by rw [h1a, h1b, (patchHeight_cases m p z q1.1.1 q1.1.2).2.2 h1.2.1.symm, add_neg_cancel]))
        have hns2 : ¬ (q2'.2.1 = q2'.1.2 ∧ q2'.2.2 = q2'.1.1) := by
          rintro ⟨h2a, h2b⟩; exact hb (h2.2.2.2.symm.trans (by rw [h2a, h2b, (patchHeight_cases m p z q2'.1.1 q2'.1.2).2.2 h2.2.1.symm, add_neg_cancel]))
        exact hno3zz h q1.1.1 q1.2.1 q1.1.2 q1.2.2 q2'.1.1 q2'.2.1 q2'.1.2 q2'.2.2 h1.1 h2.1 h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1 hns1 hns2
          (by rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; exact hne_eq (Prod.ext (Prod.ext a1.symm a2.symm) (Prod.ext b1.symm b2.symm)))
          (by rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; exact hne_sw (Prod.ext (Prod.ext b1.symm b2.symm) (Prod.ext a1.symm a2.symm)))
          (h1.2.2.2.trans h2.2.2.2.symm)
      rw [hPZ0, hZP0, hZZ_T]; omega
    · have hcross := patchedClass_cross_pz_le_two m hm p hp t₀ z hno3pz a ha b₀ h
      have hZZ0 : S.sum (fun st => (rep (Z st.1) (Z st.2) a b₀).ncard) = 0 := Finset.sum_eq_zero fun st _ => by
        have hemp : rep (Z st.1) (Z st.2) a b₀ = ∅ := by
          ext r; simp only [rep, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩, hsum⟩; have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum; rw [hx1, hx2, add_zero] at h1; exact ha h1.symm
        rw [hemp, Set.ncard_empty]
      rw [hZZ0]; dsimp only [S, rep, P, Z] at *; omega
  -- 4. Per-(s, s') representation bound ≤ 6.
  have hper_le6 : ∀ s s', ((s.val + s'.val : ℕ) : ZMod m) = h → (rep (C s) (C s') a b₀).ncard ≤ 6 := by
    intro s s' hmod
    by_cases hab : a = 0 ∧ b₀ = 0
    · rw [h00 hab s s']; by_cases hst : s = s' <;> simp only [hst, decide_true, decide_false, Bool.cond_true, Bool.cond_false] <;> omega
    · have hs := patchedClass_eq_union m p t₀ z s; have hs' := patchedClass_eq_union m p t₀ z s'
      have htot := repCount_union_decomp p hp (P s) (Z s) (P s') (Z s') hs.2 hs'.2 a b₀
      have hmem : (s, s') ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (s, s'), hmod⟩
      set f_n : Fin m × Fin m → ℕ := fun st => (nonPP st.1 st.2).ncard
      have hterm1 : f_n (s, s') ≤ S.sum f_n := Finset.single_le_sum (f := f_n) (fun _ _ => Nat.zero_le _) hmem
      have hterm2 : S.sum f_n ≤ 4 := hnonPP_le4 (not_and_or.mp hab)
      have hterm : (nonPP s s').ncard ≤ 4 := le_trans hterm1 hterm2
      have hsp := hnonPP_split s s'
      have hA : (rep (C s) (C s') a b₀).ncard = (rep (P s) (P s') a b₀).ncard + (nonPP s s').ncard := by
        rw [hsp]; dsimp only [rep, C]; rw [hs.1, hs'.1, htot]; omega
      have := hPP_le2 s s'; omega
  dsimp only [S, rep, nonPP, P, Z, C] at hPP_le2 hper_le6 h00 hnonPP_le4
  exact ⟨hPP_le2, hper_le6, h00, hnonPP_le4⟩

/-- For m ≥ 2, balanced signs ε, an odd prime p > m, slopes t₀ + s realizing ε with nonzero pairwise
sums, and patch heights avoiding 3-way P* + Z collisions, the modular sum ∑_{s + t ≡ h mod m}
R_{F_s, F_t}(a, b) for a ≠ 0 differs from m by at most 8 √(m log m) + 6. -/
theorem patchedClass_sum_nz_bound :
    ∀ (m : ℕ), 2 ≤ m → ∀ (ε : Fin m → ℤ), (∀ (h : ℕ), h < 2 * m →
      abs ((signAntidiagSum m ε h : ℤ) : ℝ) ≤ (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log
      (m : ℝ))) → ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → m < p →
      ∀ (t₀ : ZMod p), (∀ (s : Fin m), t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p) ∧
      jacobiSym (ZMod.val (t₀ + (Fin.val s : ZMod p)) : ℤ) p = ε s) → (∀ (s : Fin m),
      ∀ (t : Fin m), (t₀ + (Fin.val s : ZMod p)) + (t₀ + (Fin.val t : ZMod p)) ≠ (0 : ZMod p)) →
      ∀ (z : Fin m → Fin m → ZMod p), (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (t₂ : Fin m), ∀ (s₃ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₃ : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (t₀ + (Fin.val s₂ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ + (ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ +
      (ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p)) →
      ∀ (a : ZMod p), a ≠ (0 : ZMod p) → ∀ (b : ZMod p), ∀ (h : ZMod m),
      abs (((Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p t₀ z (Prod.fst st) ∧ Prod.snd r ∈ patchedClass m p t₀ z
      (Prod.snd st) ∧ Prod.fst r + Prod.snd r = Prod.mk a b))) : ℕ) : ℝ) - (m : ℝ)) ≤
      (8 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) + (6 : ℝ) := by
  intro m hm ε hε_bal p hp hp2 hm_lt t₀ hu_prop hu_sum_nz z hno3pz a ha b h
  set S : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => ((st.1.val + st.2.val : ℕ) : ZMod m) = h)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  have hdecomp :
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedClass m p t₀ z st.1 ∧ r.2 ∈ patchedClass m p t₀ z st.2 ∧ r.1 + r.2 = Prod.mk a b))) =
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b))) +
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b))) +
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro st hst
    have hs := patchedClass_eq_union m p t₀ z st.1
    have ht := patchedClass_eq_union m p t₀ z st.2
    rw [hs.1, ht.1, repCount_union_decomp p hp
      (patchedParabolaPart m p t₀ st.1) (patchedZeroPart m p z st.1)
      (patchedParabolaPart m p t₀ st.2) (patchedZeroPart m p z st.2) hs.2 ht.2 a b]
    have hZZ0 : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b)) = 0 := by
      have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b) = ∅ := by
        ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        have h1 : r.1.1 + r.2.1 = a := congrArg Prod.fst hsum
        rw [hx1, hx2, add_zero] at h1
        exact ha h1.symm
      rw [hemp, Set.ncard_empty]
    rw [hZZ0, add_zero]
  rw [hdecomp]
  set Nfull : ℕ := Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (t₀ + (st.1.val : ZMod p))) r.1 ∧
      Membership.mem (scaledParabola p (t₀ + (st.2.val : ZMod p))) r.2 ∧ r.1 + r.2 = Prod.mk a b)))
  set Nstar : ℕ := Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b)))
  set E1 : ℕ := Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk a b)))
  set E2 : ℕ := Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk a b)))
  have hmain : abs ((Nfull : ℝ) - (m : ℝ)) ≤ (8 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) + (2 : ℝ) :=
    scaledParabola_modular_sum_bound m hm ε hε_bal p hp hp2 t₀ hu_prop hu_sum_nz a b h
  have hdrop := patchedClass_parabola_zero_drop_le_two m hm p hp hm_lt t₀ (fun (s : Fin m) => (hu_prop s).1) a ha b h
  have hcross := patchedClass_cross_pz_le_two m hm p hp t₀ z hno3pz a ha b h
  have hNstar_le : (Nstar : ℝ) ≤ (Nfull : ℝ) := by exact_mod_cast hdrop.1
  have hNfull_le : (Nfull : ℝ) ≤ (Nstar : ℝ) + (2 : ℝ) := by exact_mod_cast hdrop.2
  have hE1_b : (0 : ℝ) ≤ (E1 : ℝ) ∧ (E1 : ℝ) ≤ (2 : ℝ) := ⟨Nat.cast_nonneg E1, by exact_mod_cast hcross.1⟩
  have hE2_b : (0 : ℝ) ≤ (E2 : ℝ) ∧ (E2 : ℝ) ≤ (2 : ℝ) := ⟨Nat.cast_nonneg E2, by exact_mod_cast hcross.2⟩
  have hmain_b := abs_le.mp hmain
  rw [abs_le]
  rw [Nat.cast_add, Nat.cast_add]
  constructor
  · linarith
  · linarith

/-- For m ≥ 2, balanced signs ε, an odd prime p, slopes t₀ + s realizing ε with nonzero pairwise
sums, and patch heights avoiding distinctness and 3-way Z + Z collisions, the modular sum ∑_{s + t ≡
h mod m} R_{F_s, F_t}(0, b) for b ≠ 0 differs from m by at most 8 √(m log m) + 4. -/
theorem patchedClass_sum_zero_nz_bound :
    ∀ (m : ℕ), 2 ≤ m → ∀ (ε : Fin m → ℤ), (∀ (h : ℕ), h < 2 * m →
      abs ((signAntidiagSum m ε h : ℤ) : ℝ) ≤ (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log
      (m : ℝ))) → ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p) ∧ jacobiSym (ZMod.val (t₀ +
      (Fin.val s : ZMod p)) : ℤ) p = ε s) → (∀ (s : Fin m),
      ∀ (t : Fin m), (t₀ + (Fin.val s : ZMod p)) + (t₀ + (Fin.val t : ZMod p)) ≠ (0 : ZMod p)) →
      ∀ (z : Fin m → Fin m → ZMod p), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) →
      patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) → (∀ (h : ZMod m), ∀ (s₁ : Fin m),
      ∀ (t₁ : Fin m), ∀ (r₁ : Fin m), ∀ (r₁' : Fin m), ∀ (s₂ : Fin m), ∀ (t₂ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₂' : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → r₁ ≠ s₁ → r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ →
      ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) → ¬ ((s₁ = s₂ ∧ r₁ = r₂) ∧ (t₁ = t₂ ∧
      r₁' = r₂')) → ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      patchHeight m p z s₁ r₁ + patchHeight m p z t₁ r₁' ≠ patchHeight m p z s₂ r₂ +
      patchHeight m p z t₂ r₂') → ∀ (b : ZMod p), b ≠ (0 : ZMod p) →
      ∀ (h : ZMod m), abs (((Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p t₀ z (Prod.fst st) ∧ Prod.snd r ∈ patchedClass m p t₀ z
      (Prod.snd st) ∧ Prod.fst r + Prod.snd r = Prod.mk (0 : ZMod p) b))) : ℕ) : ℝ) - (m : ℝ)) ≤
      (8 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) + (4 : ℝ) := by
  intro m hm ε hε_bal p hp hp2 t₀ hu_prop hu_sum_nz z hdist hno3zz b hb h
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  set S : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => ((st.1.val + st.2.val : ℕ) : ZMod m) = h)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  -- For (0, b) with b ≠ 0, R_{F_s, F_t} = R_{P_s, P_t} + R_{Z_s, Z_t}.
  have hterm_eq : ∀ (st : Prod (Fin m) (Fin m)),
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedClass m p t₀ z st.1 ∧ r.2 ∈ patchedClass m p t₀ z st.2 ∧ r.1 + r.2 = Prod.mk 0 b)) =
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        Membership.mem (scaledParabola p (u st.1)) r.1 ∧ Membership.mem (scaledParabola p (u st.2)) r.2 ∧ r.1 + r.2 = Prod.mk 0 b)) +
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk 0 b)) := by
    intro st
    have hs := patchedClass_eq_union m p t₀ z st.1
    have ht := patchedClass_eq_union m p t₀ z st.2
    rw [hs.1, ht.1, repCount_union_decomp p hp
      (patchedParabolaPart m p t₀ st.1) (patchedZeroPart m p z st.1)
      (patchedParabolaPart m p t₀ st.2) (patchedZeroPart m p z st.2) hs.2 ht.2 0 b]
    have hPP_eq :
        Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk 0 b) =
        Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          Membership.mem (scaledParabola p (u st.1)) r.1 ∧ Membership.mem (scaledParabola p (u st.2)) r.2 ∧ r.1 + r.2 = Prod.mk 0 b) := by
      ext r
      simp only [Set.mem_ofPred, patchedParabolaPart, scaledParabola, Set.mem_range]
      constructor
      · rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        exact ⟨⟨r.1.1, Prod.ext rfl hy1.symm⟩, ⟨r.2.1, Prod.ext rfl hy2.symm⟩, hsum⟩
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩
        have hx0 : x ≠ 0 := by
          intro h0
          have h1 : x + y = 0 := by
            have hfst := congrArg Prod.fst hsum; rw [← hx, ← hy] at hfst; exact hfst
          have hy0 : y = 0 := by rw [h0, zero_add] at h1; exact h1
          have h2 : x ^ 2 * ZMod.inv p (u st.1) + y ^ 2 * ZMod.inv p (u st.2) = b := by
            have hsnd := congrArg Prod.snd hsum; rw [← hx, ← hy] at hsnd; exact hsnd
          rw [h0, hy0] at h2
          simp at h2
          exact hb h2.symm
        have hy0 : y ≠ 0 := by
          intro h0
          have h1 : x + y = 0 := by
            have hfst := congrArg Prod.fst hsum; rw [← hx, ← hy] at hfst; exact hfst
          rw [h0, add_zero] at h1
          exact hx0 h1
        exact ⟨⟨by rw [← hx]; exact hx0, by rw [← hx]⟩, ⟨by rw [← hy]; exact hy0, by rw [← hy]⟩, hsum⟩
    have hPZ_0 : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk 0 b)) = 0 := by
      have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedParabolaPart m p t₀ st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk 0 b) = ∅ := by
        ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum
        rw [hx2, add_zero] at h1; exact hx1 h1
      rw [hemp, Set.ncard_empty]
    have hZP_0 : Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
        r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk 0 b)) = 0 := by
      have hemp : Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedParabolaPart m p t₀ st.2 ∧ r.1 + r.2 = Prod.mk 0 b) = ∅ := by
        ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩, hsum⟩
        have h1 : r.1.1 + r.2.1 = 0 := congrArg Prod.fst hsum
        rw [hx1, zero_add] at h1; exact hx2 h1
      rw [hemp, Set.ncard_empty]
    rw [hPP_eq, hPZ_0, hZP_0]; omega
  -- Total Z + Z contribution across S equals |T| ≤ 2 by avoidance of 3-way Z + Z collisions.
  set T : Finset (Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) :=
    Finset.filter (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) =>
      ((q.1.1.val + q.2.1.val : ℕ) : ZMod m) = h ∧
      q.1.2 ≠ q.1.1 ∧ q.2.2 ≠ q.2.1 ∧
      patchHeight m p z q.1.1 q.1.2 + patchHeight m p z q.2.1 q.2.2 = b)
      (Finset.univ : Finset (Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))))
  have hZZ_sum_eq_T :
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk 0 b))) =
      T.card := by
    have hfiber : ∀ st ∈ S,
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedZeroPart m p z st.1 ∧ r.2 ∈ patchedZeroPart m p z st.2 ∧ r.1 + r.2 = Prod.mk 0 b)) =
        (T.filter (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => Prod.mk q.1.1 q.2.1 = st)).card := by
      intro st hst
      have hmod := (Finset.mem_filter.mp hst).2
      rw [← Set.ncard_coe_finset]
      symm
      apply Set.ncard_congr
        (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m)))
             (hq : q ∈ (T.filter (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => Prod.mk q.1.1 q.2.1 = st) : Set (Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))))) =>
          Prod.mk (Prod.mk (0 : ZMod p) (patchHeight m p z q.1.1 q.1.2))
                  (Prod.mk (0 : ZMod p) (patchHeight m p z q.2.1 q.2.2)))
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hT := (Finset.mem_filter.mp hq'.1).2
        have h1 : q.1.1 = st.1 := (Prod.ext_iff.mp hq'.2).1
        have h2 : q.2.1 = st.2 := (Prod.ext_iff.mp hq'.2).2
        exact ⟨⟨rfl, q.1.2, by rw [← h1]; exact hT.2.1, by rw [h1]⟩,
               ⟨rfl, q.2.2, by rw [← h2]; exact hT.2.2.1, by rw [h2]⟩,
               Prod.ext (by simp) hT.2.2.2⟩
      · intro q1 q2 hq1 hq2 heq
        have hq1' := Finset.mem_filter.mp hq1
        have hq2' := Finset.mem_filter.mp hq2
        have hT1 := (Finset.mem_filter.mp hq1'.1).2
        have hT2 := (Finset.mem_filter.mp hq2'.1).2
        have hs1 : q1.1.1 = q2.1.1 := (Prod.ext_iff.mp hq1'.2).1.trans (Prod.ext_iff.mp hq2'.2).1.symm
        have ht1 : q1.2.1 = q2.2.1 := (Prod.ext_iff.mp hq1'.2).2.trans (Prod.ext_iff.mp hq2'.2).2.symm
        have hw1 : patchHeight m p z q1.1.1 q1.1.2 = patchHeight m p z q2.1.1 q2.1.2 :=
          congrArg (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) => r.1.2) heq
        have hw2 : patchHeight m p z q1.2.1 q1.2.2 = patchHeight m p z q2.2.1 q2.2.2 :=
          congrArg (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) => r.2.2) heq
        have hr1 : q1.1.2 = q2.1.2 := by
          by_contra hne
          exact hdist q1.1.1 q1.1.2 q2.1.1 q2.1.2 hT1.2.1.symm hT2.2.1.symm (Or.inr hne) hw1
        have hr2 : q1.2.2 = q2.2.2 := by
          by_contra hne
          exact hdist q1.2.1 q1.2.2 q2.2.1 q2.2.2 hT1.2.2.1.symm hT2.2.2.1.symm (Or.inr hne) hw2
        exact Prod.ext (Prod.ext hs1 hr1) (Prod.ext ht1 hr2)
      · intro r ⟨⟨hx1, r1, hr1, hy1⟩, ⟨hx2, r2, hr2, hy2⟩, hsum⟩
        set q := Prod.mk (Prod.mk st.1 r1) (Prod.mk st.2 r2)
        have h2 : patchHeight m p z st.1 r1 + patchHeight m p z st.2 r2 = b := by
          have hsnd : r.1.2 + r.2.2 = b := congrArg Prod.snd hsum
          rw [hy1, hy2] at hsnd; exact hsnd
        have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hmod, hr1, hr2, h2⟩
        have hqf : q ∈ T.filter (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => Prod.mk q.1.1 q.2.1 = st) :=
          Finset.mem_filter.mpr ⟨hqT, rfl⟩
        exact ⟨q, hqf, Prod.ext (Prod.ext hx1.symm hy1.symm) (Prod.ext hx2.symm hy2.symm)⟩
    rw [Finset.sum_congr rfl hfiber]
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (f := fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => Prod.mk q.1.1 q.2.1)
      (s := T) (t := S) (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) (hq : q ∈ T) =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ (Prod.mk q.1.1 q.2.1), (Finset.mem_filter.mp hq).2.1⟩)
  have hT_le2 : T.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ T.card := by omega
    rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨q1, hq1⟩
    have h2_pos : 0 < (T.erase q1).card := by rw [Finset.card_erase_of_mem hq1]; omega
    rcases Finset.card_pos.mp h2_pos with ⟨q2, hq2e⟩
    have hq2_ne1 : q2 ≠ q1 := (Finset.mem_erase.mp hq2e).1
    have hq2 : q2 ∈ T := (Finset.mem_erase.mp hq2e).2
    have h3_pos : 0 < ((T.erase q1).erase q2).card := by
      rw [Finset.card_erase_of_mem hq2e, Finset.card_erase_of_mem hq1]; omega
    rcases Finset.card_pos.mp h3_pos with ⟨q3, hq3e⟩
    have hq3_ne2 : q3 ≠ q2 := (Finset.mem_erase.mp hq3e).1
    have hq3_ne1 : q3 ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3e).2).1
    have hq3 : q3 ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3e).2).2
    have hpick : ∃ q' ∈ T, q' ≠ q1 ∧ q' ≠ Prod.swap q1 := by
      by_cases h2s : q2 = Prod.swap q1
      · exact ⟨q3, hq3, hq3_ne1, fun (h3s : q3 = Prod.swap q1) => hq3_ne2 (h3s.trans h2s.symm)⟩
      · exact ⟨q2, hq2, hq2_ne1, h2s⟩
    rcases hpick with ⟨q2', hq2', hne_eq, hne_sw⟩
    have h1 := (Finset.mem_filter.mp hq1).2
    have h2 := (Finset.mem_filter.mp hq2').2
    have hns1 : ¬ (q1.2.1 = q1.1.2 ∧ q1.2.2 = q1.1.1) := by
      rintro ⟨ha, hb'⟩
      have hsum0 : patchHeight m p z q1.1.1 q1.1.2 + patchHeight m p z q1.2.1 q1.2.2 = 0 := by
        rw [ha, hb', (patchHeight_cases m p z q1.1.1 q1.1.2).2.2 h1.2.1.symm, add_neg_cancel]
      exact hb (h1.2.2.2.symm.trans hsum0)
    have hns2 : ¬ (q2'.2.1 = q2'.1.2 ∧ q2'.2.2 = q2'.1.1) := by
      rintro ⟨ha, hb'⟩
      have hsum0 : patchHeight m p z q2'.1.1 q2'.1.2 + patchHeight m p z q2'.2.1 q2'.2.2 = 0 := by
        rw [ha, hb', (patchHeight_cases m p z q2'.1.1 q2'.1.2).2.2 h2.2.1.symm, add_neg_cancel]
      exact hb (h2.2.2.2.symm.trans hsum0)
    have hneq1 : ¬ ((q1.1.1 = q2'.1.1 ∧ q1.1.2 = q2'.1.2) ∧ (q1.2.1 = q2'.2.1 ∧ q1.2.2 = q2'.2.2)) := by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      exact hne_eq (Prod.ext (Prod.ext a1.symm a2.symm) (Prod.ext b1.symm b2.symm))
    have hneq2 : ¬ ((q1.1.1 = q2'.2.1 ∧ q1.1.2 = q2'.2.2) ∧ (q1.2.1 = q2'.1.1 ∧ q1.2.2 = q2'.1.2)) := by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      exact hne_sw (Prod.ext (Prod.ext b1.symm b2.symm) (Prod.ext a1.symm a2.symm))
    exact hno3zz h q1.1.1 q1.2.1 q1.1.2 q1.2.2 q2'.1.1 q2'.2.1 q2'.1.2 q2'.2.2
      h1.1 h2.1 h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1 hns1 hns2 hneq1 hneq2 (h1.2.2.2.trans h2.2.2.2.symm)
  set Np : ℕ := Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (u st.1)) r.1 ∧ Membership.mem (scaledParabola p (u st.2)) r.2 ∧ r.1 + r.2 = Prod.mk 0 b)))
  have hsum_split :
      Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
        Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
          r.1 ∈ patchedClass m p t₀ z st.1 ∧ r.2 ∈ patchedClass m p t₀ z st.2 ∧ r.1 + r.2 = Prod.mk 0 b))) =
      Np + T.card := by
    rw [Finset.sum_congr rfl (fun (st : Prod (Fin m) (Fin m)) (hst : st ∈ S) => hterm_eq st),
        Finset.sum_add_distrib, hZZ_sum_eq_T]
  rw [hsum_split, Nat.cast_add]
  have hmain : abs ((Np : ℝ) - (m : ℝ)) ≤ (8 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) + (2 : ℝ) :=
    scaledParabola_modular_sum_bound m hm ε hε_bal p hp hp2 t₀ hu_prop hu_sum_nz 0 b h
  have hT_real : (0 : ℝ) ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ (2 : ℝ) :=
    ⟨Nat.cast_nonneg T.card, by exact_mod_cast hT_le2⟩
  have htri := abs_add_le ((Np : ℝ) - (m : ℝ)) (T.card : ℝ)
  have hrew : (Np : ℝ) + (T.card : ℝ) - (m : ℝ) = ((Np : ℝ) - (m : ℝ)) + (T.card : ℝ) := by ring
  rw [hrew]
  rw [abs_of_nonneg hT_real.1] at htri
  linarith

end Erdos66
