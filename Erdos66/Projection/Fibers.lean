module

public import Erdos66.Projection.Concentration

/-! # A linear change of coordinates controlling projected weights -/

@[expose] public section

namespace Erdos66

/-- The prefix projection sending a 16-plane tuple y : Fin 16 → (ZMod p)² to its first r coordinates
for r ≤ 16. -/
noncomputable def planePrefixProj :
    ∀ (p : ℕ), ∀ (r : ℕ), r ≤ (16 : ℕ) → (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin r →
      Prod (ZMod p) (ZMod p)) :=
  fun (p : ℕ) (r : ℕ) (hr : r ≤ (16 : ℕ)) (y : Fin 16 → Prod (ZMod p) (ZMod p)) (t : Fin r) =>
    y (Fin.mk (Fin.val t) (Nat.lt_of_lt_of_le (Fin.isLt t) hr))

/-- For a prime p and any two linearly independent pairs (u₁, u₂) and (v₁, v₂) in (Fin 16 → (ZMod
p)²), there exists a (ZMod p)-linear automorphism mapping u₁ to v₁ and u₂ to v₂. -/
theorem linearEquiv_exists_map_indep_pair :
    ∀ (p : ℕ), Nat.Prime p → ∀ (u₁ : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (u₂ : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 →
      Prod (ZMod p) (ZMod p)), u₁ ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) →
      (∀ (t : ZMod p), u₂ ≠ SMul.smul t u₁) → v₁ ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) →
      (∀ (t : ZMod p), v₂ ≠ SMul.smul t v₁) → ∃ (A : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))), A u₁ = v₁ ∧ A u₂ = v₂ := by
  intro p hp u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let K := ZMod p
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let fu : Fin 2 → V := fun i => if i = 0 then u₁ else u₂
  let fv : Fin 2 → V := fun i => if i = 0 then v₁ else v₂
  have hli_u : LinearIndependent K fu := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • u₁ + g 1 • u₂ = 0 := by simpa [fu, Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      have hsub : u₂ = (-(g 1)⁻¹ * g 0) • u₁ := by
        have h1 : g 1 • u₂ = -(g 0 • u₁) := eq_neg_of_add_eq_zero_right hsum
        have h2 : (g 1)⁻¹ • (g 1 • u₂) = (g 1)⁻¹ • (-(g 0 • u₁)) := congrArg (fun x => (g 1)⁻¹ • x) h1
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
        rw [h2, smul_neg, smul_smul, neg_mul]
        exact (neg_smul ((g 1)⁻¹ * g 0) u₁).symm
      exact hu₂ (-(g 1)⁻¹ * g 0) hsub
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hu₁
    fin_cases i
    · exact hg0
    · exact hg1
  have hli_v : LinearIndependent K fv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • v₁ + g 1 • v₂ = 0 := by simpa [fv, Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      have hsub : v₂ = (-(g 1)⁻¹ * g 0) • v₁ := by
        have h1 : g 1 • v₂ = -(g 0 • v₁) := eq_neg_of_add_eq_zero_right hsum
        have h2 : (g 1)⁻¹ • (g 1 • v₂) = (g 1)⁻¹ • (-(g 0 • v₁)) := congrArg (fun x => (g 1)⁻¹ • x) h1
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
        rw [h2, smul_neg, smul_smul, neg_mul]
        exact (neg_smul ((g 1)⁻¹ * g 0) v₁).symm
      exact hv₂ (-(g 1)⁻¹ * g 0) hsub
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv₁
    fin_cases i
    · exact hg0
    · exact hg1
  -- Decompose V as the 2-dimensional span plus a complementary subspace.
  let Su : Submodule K V := Submodule.span K (Set.range fu)
  let Sv : Submodule K V := Submodule.span K (Set.range fv)
  obtain ⟨Wu, hWu⟩ := Submodule.exists_isCompl Su
  obtain ⟨Wv, hWv⟩ := Submodule.exists_isCompl Sv
  have hfr_u : Module.finrank K Su = 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span hli_u)]
    simp
  have hfr_v : Module.finrank K Sv = 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span hli_v)]
    simp
  have hfr_W : Module.finrank K Wu = Module.finrank K Wv := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWu
    have h2 := Submodule.finrank_add_eq_of_isCompl hWv
    omega
  let eS : Su ≃ₗ[K] Sv := (Module.Basis.span hli_u).equiv (Module.Basis.span hli_v) (Equiv.refl (Fin 2))
  let eW : Wu ≃ₗ[K] Wv := LinearEquiv.ofFinrankEq Wu Wv hfr_W
  let eProd : V ≃ₗ[K] V :=
    (Su.prodEquivOfIsCompl Wu hWu).symm.trans ((LinearEquiv.prodCongr eS eW).trans (Sv.prodEquivOfIsCompl Wv hWv))
  have h0W : eW 0 = 0 := LinearEquiv.map_zero eW
  use eProd
  constructor
  · have hu_mem : u₁ ∈ Su := Submodule.subset_span ⟨0, rfl⟩
    have hsymm : (Su.prodEquivOfIsCompl Wu hWu).symm u₁ = (⟨u₁, hu_mem⟩, 0) := by
      apply (Su.prodEquivOfIsCompl Wu hWu).injective
      rw [LinearEquiv.apply_symm_apply]
      change u₁ = u₁ + (0 : V)
      exact (add_zero u₁).symm
    have heS : (eS ⟨u₁, hu_mem⟩ : V) = v₁ := by
      have h1 : (⟨u₁, hu_mem⟩ : Su) = Module.Basis.span hli_u 0 := by
        apply Subtype.ext
        exact (congrArg Subtype.val (Module.Basis.span_apply hli_u 0)).symm
      rw [h1]
      dsimp [eS]
      rw [Module.Basis.equiv_apply]
      exact congrArg Subtype.val (Module.Basis.span_apply hli_v 0)
    have hstep : eProd u₁ = (Sv.prodEquivOfIsCompl Wv hWv) (eS ⟨u₁, hu_mem⟩, eW 0) := by
      dsimp [eProd]
      rw [hsymm]
    rw [hstep]
    change (eS ⟨u₁, hu_mem⟩ : V) + (eW 0 : V) = v₁
    rw [heS, h0W]
    exact add_zero v₁
  · have hu_mem : u₂ ∈ Su := Submodule.subset_span ⟨1, rfl⟩
    have hsymm : (Su.prodEquivOfIsCompl Wu hWu).symm u₂ = (⟨u₂, hu_mem⟩, 0) := by
      apply (Su.prodEquivOfIsCompl Wu hWu).injective
      rw [LinearEquiv.apply_symm_apply]
      change u₂ = u₂ + (0 : V)
      exact (add_zero u₂).symm
    have heS : (eS ⟨u₂, hu_mem⟩ : V) = v₂ := by
      have h1 : (⟨u₂, hu_mem⟩ : Su) = Module.Basis.span hli_u 1 := by
        apply Subtype.ext
        exact (congrArg Subtype.val (Module.Basis.span_apply hli_u 1)).symm
      rw [h1]
      dsimp [eS]
      rw [Module.Basis.equiv_apply]
      exact congrArg Subtype.val (Module.Basis.span_apply hli_v 1)
    have hstep : eProd u₂ = (Sv.prodEquivOfIsCompl Wv hWv) (eS ⟨u₂, hu_mem⟩, eW 0) := by
      dsimp [eProd]
      rw [hsymm]
    rw [hstep]
    change (eS ⟨u₂, hu_mem⟩ : V) + (eW 0 : V) = v₂
    rw [heS, h0W]
    exact add_zero v₂

/-- For a prime p and any scalar-closed subset S of (Fin 16 → (ZMod p)²) containing 0, the number of
linearly independent ordered pairs in S × S equals (|S| - 1) * (|S| - p). -/
theorem planeIndepPairs_ncard :
    ∀ (p : ℕ), Nat.Prime p → ∀ (S : Set (Fin 16 → Prod (ZMod p) (ZMod p))), (0 : Fin 16 →
      Prod (ZMod p) (ZMod p)) ∈ S → (∀ (v : Fin 16 → Prod (ZMod p) (ZMod p)), v ∈ S →
      ∀ (t : ZMod p), SMul.smul t v ∈ S) → Set.ncard (Set.ofPred (fun (q : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))) => Prod.fst q ∈ S ∧ Prod.snd q ∈ S ∧
      Prod.fst q ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) ∧
      ∀ (t : ZMod p), Prod.snd q ≠ SMul.smul t (Prod.fst q))) =
      (Set.ncard S - (1 : ℕ)) * (Set.ncard S - p) := by
  intro p hp S h0S hsmulS
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let H : Finset V := Finset.univ.filter (fun v => v ∈ S)
  have hH_card : Set.ncard S = H.card := by
    rw [← Set.ncard_coe_finset H]
    congr 1
    ext v
    simp [H]
  let Pset : Finset (Prod V V) := (H ×ˢ H).filter (fun q => q.1 ≠ 0 ∧ ∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1)
  have hP_card : Set.ncard (Set.ofPred (fun (q : Prod V V) => q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ 0 ∧ ∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1)) = Pset.card := by
    rw [← Set.ncard_coe_finset Pset]
    congr 1
    ext q
    simp [Pset, H, and_assoc]
  rw [hP_card, hH_card]
  have h0H : (0 : V) ∈ H := by
    simp [H, h0S]
  -- Partition independent pairs by their first coordinate v₁ ∈ H \ {0}.
  let Hnz : Finset V := H.filter (fun v => v ≠ 0)
  have hHnz_card : Hnz.card = H.card - 1 := by
    have hsub : Hnz = H.erase (0 : V) := by
      ext v
      simp [Hnz, and_comm]
    rw [hsub, Finset.card_erase_of_mem h0H]
  have hbi : Pset = Hnz.biUnion (fun v₁ => (H.filter (fun v₂ => ∀ (t : ZMod p), v₂ ≠ SMul.smul t v₁)).map
      ⟨fun v₂ => (v₁, v₂), fun a b hab => (Prod.mk.inj hab).2⟩) := by
    ext q
    simp only [Pset, Hnz, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnz, hind⟩
      exact ⟨q.1, ⟨h1, hnz⟩, q.2, ⟨h2, hind⟩, rfl⟩
    · rintro ⟨v₁, ⟨hv₁, hnz⟩, v₂, ⟨hv₂, hind⟩, hq⟩
      rw [← hq]
      exact ⟨⟨hv₁, hv₂⟩, hnz, hind⟩
  rw [hbi, Finset.card_biUnion]
  · have hsum : Finset.sum Hnz (fun v₁ => ((H.filter (fun v₂ => ∀ (t : ZMod p), v₂ ≠ SMul.smul t v₁)).map
        ⟨fun v₂ => (v₁, v₂), fun a b hab => (Prod.mk.inj hab).2⟩).card) =
        Finset.sum Hnz (fun v₁ => H.card - p) := by
      apply Finset.sum_congr rfl
      intro v₁ hv₁
      simp only [Hnz, Finset.mem_filter] at hv₁
      rw [Finset.card_map]
      let line : Finset V := Finset.univ.image (fun (t : ZMod p) => SMul.smul t v₁)
      have hline_sub : line ⊆ H := by
        intro x hx
        simp only [line, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨t, rfl⟩ := hx
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ ⊢
        exact hsmulS v₁ hv₁.1 t
      have hline_card : line.card = p := by
        rw [Finset.card_image_of_injective]
        · simp [ZMod.card]
        · intro t₁ t₂ ht
          have hdiff : (t₁ - t₂) • v₁ = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact ht
          have hzero : t₁ - t₂ = 0 := (smul_eq_zero.mp hdiff).resolve_right hv₁.2
          exact sub_eq_zero.mp hzero
      have hfilt : H.filter (fun v₂ => ∀ (t : ZMod p), v₂ ≠ SMul.smul t v₁) = H \ line := by
        ext v₂
        simp [line, eq_comm]
      rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hline_sub, hline_card]
    rw [hsum, Finset.sum_const, smul_eq_mul, hHnz_card]
  · intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_map] at hq₁ hq₂
    obtain ⟨a, ha, rfl⟩ := hq₁
    obtain ⟨b, hb, hba⟩ := hq₂
    exact hne (Prod.mk.inj hba).1.symm

/-- For a prime p and any two nonzero vectors u, v in (Fin 16 → (ZMod p)²), there exists a (ZMod
p)-linear automorphism sending u to v. -/
theorem linearEquiv_exists_map_nonzero :
    ∀ (p : ℕ), Nat.Prime p → ∀ (u : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (v : Fin 16 →
      Prod (ZMod p) (ZMod p)), u ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) → v ≠ (0 : Fin 16 →
      Prod (ZMod p) (ZMod p)) → ∃ (A : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))), A u = v := by
  intro p hp u v hu hv
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let K := ZMod p
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let fu : Fin 1 → V := fun i => u
  let fv : Fin 1 → V := fun i => v
  have hli_u : LinearIndependent K fu := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 : g 0 • u = 0 := by simpa [fu] using hg
    exact (smul_eq_zero.mp h0).resolve_right hu
  have hli_v : LinearIndependent K fv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 : g 0 • v = 0 := by simpa [fv] using hg
    exact (smul_eq_zero.mp h0).resolve_right hv
  -- Decompose V as the span of u (resp. v) plus a complementary subspace of equal finrank.
  let Su : Submodule K V := Submodule.span K (Set.range fu)
  let Sv : Submodule K V := Submodule.span K (Set.range fv)
  obtain ⟨Wu, hWu⟩ := Submodule.exists_isCompl Su
  obtain ⟨Wv, hWv⟩ := Submodule.exists_isCompl Sv
  have hfr_u : Module.finrank K Su = 1 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span hli_u)]
    simp
  have hfr_v : Module.finrank K Sv = 1 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span hli_v)]
    simp
  have hfr_W : Module.finrank K Wu = Module.finrank K Wv := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWu
    have h2 := Submodule.finrank_add_eq_of_isCompl hWv
    omega
  let eS : Su ≃ₗ[K] Sv := (Module.Basis.span hli_u).equiv (Module.Basis.span hli_v) (Equiv.refl (Fin 1))
  let eW : Wu ≃ₗ[K] Wv := LinearEquiv.ofFinrankEq Wu Wv hfr_W
  let eProd : V ≃ₗ[K] V :=
    (Su.prodEquivOfIsCompl Wu hWu).symm.trans ((LinearEquiv.prodCongr eS eW).trans (Sv.prodEquivOfIsCompl Wv hWv))
  use eProd
  have hu_mem : u ∈ Su := Submodule.subset_span ⟨0, rfl⟩
  have hsymm : (Su.prodEquivOfIsCompl Wu hWu).symm u = (⟨u, hu_mem⟩, 0) := by
    apply (Su.prodEquivOfIsCompl Wu hWu).injective
    rw [LinearEquiv.apply_symm_apply]
    change u = u + (0 : V)
    exact (add_zero u).symm
  have heS : (eS ⟨u, hu_mem⟩ : V) = v := by
    have h1 : (⟨u, hu_mem⟩ : Su) = Module.Basis.span hli_u 0 := by
      apply Subtype.ext
      exact (congrArg Subtype.val (Module.Basis.span_apply hli_u 0)).symm
    rw [h1]
    dsimp [eS]
    rw [Module.Basis.equiv_apply]
    exact congrArg Subtype.val (Module.Basis.span_apply hli_v 0)
  have h0W : eW 0 = 0 := LinearEquiv.map_zero eW
  have hstep : eProd u = (Sv.prodEquivOfIsCompl Wv hWv) (eS ⟨u, hu_mem⟩, eW 0) := by
    dsimp [eProd]
    rw [hsymm]
  rw [hstep]
  change (eS ⟨u, hu_mem⟩ : V) + (eW 0 : V) = v
  rw [heS, h0W]
  exact add_zero v

/-- The total weight of a function w on (Fin 16 → (ZMod p)²) over the fiber where the r-plane prefix
of U x equals a. -/
noncomputable def planeFiberMass :
    ∀ (p : ℕ), ∀ (r : ℕ), r ≤ (16 : ℕ) → ((Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ) →
      LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) → (Fin r → Prod (ZMod p) (ZMod p)) → ℝ :=
  fun (p : ℕ) (r : ℕ) (hr : r ≤ (16 : ℕ)) (w : (Fin 16 → Prod (ZMod p) (ZMod p)) →
    ℝ) (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
    Prod (ZMod p) (ZMod p))) (a : Fin r → Prod (ZMod p) (ZMod p)) =>
    finsum (Set.indicator (Set.ofPred (fun (x : Fin 16 →
    Prod (ZMod p) (ZMod p)) => planePrefixProj p r hr (U x) = a)) w)

/-- The sum of w(x) w(y) w(z) over all non-collinear triples (x, y, z) lying in the same r-plane
prefix fiber of U. -/
noncomputable def planeNoncollinearTripleMass :
    ∀ (p : ℕ), ∀ (r : ℕ), r ≤ (16 : ℕ) → ((Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ) →
      LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ :=
  fun (p : ℕ) (r : ℕ) (hr : r ≤ (16 : ℕ)) (w : (Fin 16 → Prod (ZMod p) (ZMod p)) →
    ℝ) (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
    Prod (ZMod p) (ZMod p))) => finsum (fun (x : Fin 16 →
    Prod (ZMod p) (ZMod p)) => finsum (fun (y : Fin 16 →
    Prod (ZMod p) (ZMod p)) => finsum (Set.indicator (Set.ofPred (fun (z : Fin 16 →
    Prod (ZMod p) (ZMod p)) => y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
    planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) ∧
    planePrefixProj p r hr (U z) = planePrefixProj p r hr (U x))) (fun (z : Fin 16 →
    Prod (ZMod p) (ZMod p)) => w x * w y * w z))))

/-- For a prime p and r ≤ 16, the kernel of the r-plane prefix projection on (Fin 16 → (ZMod p)²)
has cardinality p^(32 - 2r). -/
theorem planePrefixKernel_ncard :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), ∀ (hr : r ≤ (16 : ℕ)), Set.ncard (Set.ofPred (fun (v : Fin 16 →
      Prod (ZMod p) (ZMod p)) => planePrefixProj p r hr v = (0 : Fin r →
      Prod (ZMod p) (ZMod p)))) = p ^ (32 - 2 * r) := by
  intro p hp r hr
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let Kr : Finset V := Finset.univ.filter (fun v => planePrefixProj p r hr v = 0)
  have hncard : Set.ncard (Set.ofPred (fun (v : V) => planePrefixProj p r hr v = 0)) = Kr.card := by
    rw [← Set.ncard_coe_finset Kr]
    congr 1
    ext v
    simp [Kr]
  rw [hncard]
  -- Identify the prefix kernel with the remaining 16 - r plane coordinates.
  let eKr : {v : V // planePrefixProj p r hr v = 0} ≃ (Fin (16 - r) → Prod (ZMod p) (ZMod p)) :=
    { toFun := fun v k => v.val ⟨r + k.val, by omega⟩
      invFun := fun g =>
        ⟨fun i => if h : i.val < r then (0, 0) else g ⟨i.val - r, by omega⟩, by
          funext t
          simp only [planePrefixProj, Pi.zero_apply]
          rw [dite_eq_left t.isLt]
          rfl⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        dsimp only
        by_cases h : i.val < r
        · rw [dite_eq_left h]
          have h0 := congrFun v.property ⟨i.val, h⟩
          exact h0.symm
        · rw [dite_eq_right h]
          have hi : (⟨r + (i.val - r), by omega⟩ : Fin 16) = i := by
            apply Fin.ext
            dsimp only
            omega
          rw [hi]
      right_inv := fun g => by
        funext k
        dsimp only
        have hnot : ¬(r + k.val < r) := by omega
        rw [dite_eq_right hnot]
        have hk : (⟨r + k.val - r, by omega⟩ : Fin (16 - r)) = k := by
          apply Fin.ext
          dsimp only
          omega
        rw [hk] }
  have h1 : Kr.card = Fintype.card {v : V // planePrefixProj p r hr v = 0} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr eKr]
  have h2 : Fintype.card (Fin (16 - r) → Prod (ZMod p) (ZMod p)) = (p * p) ^ (16 - r) := by
    simp [Fintype.card_prod, ZMod.card]
  rw [h2, ← pow_two, ← pow_mul]
  congr 1
  omega

/-- The centered squared-deviation sum of the r-plane fiber masses of w under U around the uniform
fiber average (∑ w) / p^(2r). -/
noncomputable def planeFiberVar :
    ∀ (p : ℕ), ∀ (r : ℕ), r ≤ (16 : ℕ) → ((Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ) →
      LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ :=
  fun (p : ℕ) (r : ℕ) (hr : r ≤ (16 : ℕ)) (w : (Fin 16 → Prod (ZMod p) (ZMod p)) →
    ℝ) (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
    Prod (ZMod p) (ZMod p))) => finsum (fun (a : Fin r →
    Prod (ZMod p) (ZMod p)) => (planeFiberMass p r hr w U a - finsum w / ((p : ℝ) ^ (2 * r))) ^ (2 : ℕ))

/-- For a prime p, r ≤ 13, and any linearly independent pair (d₁, d₂) in (Fin 16 → (ZMod p)²), the
fraction of linear automorphisms U sending both d₁ and d₂ into the r-plane prefix kernel is at most
p^(-4r). -/
theorem gl_prefixKernel_indep_pair_prob :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), ∀ (hr : r ≤ (13 : ℕ)), ∀ (d₁ : Fin 16 → Prod (ZMod p) (ZMod p)),
      ∀ (d₂ : Fin 16 → Prod (ZMod p) (ZMod p)), d₁ ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) →
      (∀ (t : ZMod p), d₂ ≠ SMul.smul t d₁) → (Set.ncard (Set.ofPred (fun (U : LinearEquiv (RingHom.id
      (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))) => planePrefixProj p r (Nat.le_trans hr (Nat.le_add_right (13 : ℕ)
      (3 : ℕ))) (U d₁) = (0 : Fin r → Prod (ZMod p) (ZMod p)) ∧
      planePrefixProj p r (Nat.le_trans hr (Nat.le_add_right (13 : ℕ) (3 : ℕ))) (U d₂) = (0 : Fin r →
      Prod (ZMod p) (ZMod p)))) : ℝ) / (Set.ncard (Set.univ : Set (LinearEquiv (RingHom.id (ZMod p))
      (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)))) : ℝ) ≤
      (1 : ℝ) / ((p : ℝ) ^ (4 * r)) := by
  intro p hp r hr d₁ d₂ hd₁ hd₂
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr16 : r ≤ 16 := Nat.le_trans hr (Nat.le_add_right 13 3)
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let G := LinearEquiv (RingHom.id (ZMod p)) V V
  have hGfin : Finite G := Finite.of_injective (fun (U : G) => (U : V → V)) DFunLike.coe_injective
  let : Fintype G := Fintype.ofFinite G
  have hcardV : Set.ncard (Set.univ : Set V) = p ^ 32 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have h1 : Fintype.card V = (p * p) ^ 16 := by
      simp [V, Fintype.card_prod, ZMod.card]
    rw [h1]
    ring
  let KrSet : Set V := Set.ofPred (fun v => planePrefixProj p r hr16 v = 0)
  let Kr : Finset V := Finset.univ.filter (fun v => planePrefixProj p r hr16 v = 0)
  have hcardKrSet : Set.ncard KrSet = p ^ (32 - 2 * r) := planePrefixKernel_ncard p hp r hr16
  -- All independent-pair target fibers {U ∈ G | U d₁ = v₁ ∧ U d₂ = v₂} have equal cardinality c2.
  let fib2 : Prod V V → Finset G := fun q => Finset.univ.filter (fun U => U d₁ = q.1 ∧ U d₂ = q.2)
  let c2 : ℕ := (fib2 (d₁, d₂)).card
  have hc2_eq : ∀ (q : Prod V V), q.1 ≠ 0 → (∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1) → (fib2 q).card = c2 := by
    intro q hq1 hq2
    obtain ⟨A, hA1, hA2⟩ := linearEquiv_exists_map_indep_pair p hp d₁ d₂ q.1 q.2 hd₁ hd₂ hq1 hq2
    have hbij : (fib2 (d₁, d₂)).card = (fib2 q).card := by
      apply Finset.card_bij (fun U hU => U.trans A)
      · intro U hU
        simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
        constructor
        · change A (U d₁) = q.1; rw [hU.1, hA1]
        · change A (U d₂) = q.2; rw [hU.2, hA2]
      · intro U₁ hU₁ U₂ hU₂ heq
        apply LinearEquiv.ext
        intro x
        exact A.injective (LinearEquiv.congr_fun heq x)
      · intro U hU
        have hmem : U.trans A.symm ∈ fib2 (d₁, d₂) := by
          simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
          constructor
          · change A.symm (U d₁) = d₁; rw [hU.1, ← hA1, LinearEquiv.symm_apply_apply]
          · change A.symm (U d₂) = d₂; rw [hU.2, ← hA2, LinearEquiv.symm_apply_apply]
        use U.trans A.symm, hmem
        apply LinearEquiv.ext
        intro x
        change A (A.symm (U x)) = U x
        exact LinearEquiv.apply_symm_apply A (U x)
    exact hbij.symm
  have hc2_pos : 0 < c2 := by
    apply Finset.card_pos.mpr
    use LinearEquiv.refl (ZMod p) V
    simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rfl, rfl⟩
  have hU_indep : ∀ (U : G), U d₁ ≠ 0 ∧ ∀ (t : ZMod p), U d₂ ≠ SMul.smul t (U d₁) := by
    intro U
    constructor
    · intro h0
      exact hd₁ (U.injective (by rw [h0, LinearEquiv.map_zero]))
    · intro t ht
      have h1 : U d₂ = U (SMul.smul t d₁) := by
        rw [ht]
        change t • U d₁ = U (t • d₁)
        exact (LinearEquiv.map_smul U t d₁).symm
      exact hd₂ t (U.injective h1)
  -- Count independent pairs in V and in KrSet using planeIndepPairs_ncard.
  let IndV : Finset (Prod V V) := ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
    (fun q => q.1 ≠ 0 ∧ ∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1)
  let IndKr : Finset (Prod V V) := (Kr ×ˢ Kr).filter
    (fun q => q.1 ≠ 0 ∧ ∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1)
  have hIndV_card : IndV.card = (p ^ 32 - 1) * (p ^ 32 - p) := by
    have h1 := planeIndepPairs_ncard p hp (Set.univ : Set V) (Set.mem_univ 0) (fun v hv t => Set.mem_univ (SMul.smul t v))
    rw [hcardV] at h1
    rw [← Set.ncard_coe_finset IndV]
    have heq : (IndV : Set (Prod V V)) = Set.ofPred (fun (q : Prod V V) => q.1 ∈ (Set.univ : Set V) ∧ q.2 ∈ (Set.univ : Set V) ∧ q.1 ≠ 0 ∧ ∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1) := by
      ext q
      simp [IndV]
    rw [heq]
    exact h1
  have h0_mem_KrSet : (0 : V) ∈ KrSet := by
    change planePrefixProj p r hr16 (0 : V) = 0
    funext t
    rfl
  have hsmul_KrSet : ∀ (v : V), v ∈ KrSet → ∀ (t : ZMod p), SMul.smul t v ∈ KrSet := by
    intro v hv t
    change planePrefixProj p r hr16 (SMul.smul t v) = 0
    funext i
    have hi : v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr16⟩ = (0, 0) := congrFun hv i
    change t • (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr16⟩) = (0, 0)
    rw [hi]
    exact smul_zero t
  have hIndKr_card : IndKr.card = (p ^ (32 - 2 * r) - 1) * (p ^ (32 - 2 * r) - p) := by
    have h1 := planeIndepPairs_ncard p hp KrSet h0_mem_KrSet hsmul_KrSet
    rw [hcardKrSet] at h1
    rw [← Set.ncard_coe_finset IndKr]
    have heq : (IndKr : Set (Prod V V)) = Set.ofPred (fun (q : Prod V V) => q.1 ∈ KrSet ∧ q.2 ∈ KrSet ∧ q.1 ≠ 0 ∧ ∀ (t : ZMod p), q.2 ≠ SMul.smul t q.1) := by
      ext q
      simp only [IndKr, Kr, KrSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    exact h1
  have hcardG : Fintype.card G = (p ^ 32 - 1) * (p ^ 32 - p) * c2 := by
    have hpart : (Finset.univ : Finset G).card = Finset.sum IndV (fun q => (fib2 q).card) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext U
        simp only [Finset.mem_univ, Finset.mem_biUnion, IndV, fib2, Finset.mem_filter, Finset.mem_product, true_and, true_iff]
        exact ⟨(U d₁, U d₂), hU_indep U, rfl, rfl⟩
      · intro q₁ hq₁ q₂ hq₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro U hU₁ hU₂
        simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
        exact hne (Prod.ext (hU₁.1.symm.trans hU₂.1) (hU₁.2.symm.trans hU₂.2))
    rw [Finset.card_univ] at hpart
    rw [hpart]
    have hsum : Finset.sum IndV (fun q => (fib2 q).card) = Finset.sum IndV (fun q => c2) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [IndV, Finset.mem_filter] at hq
      exact hc2_eq q hq.2.1 hq.2.2
    rw [hsum, Finset.sum_const, smul_eq_mul, hIndV_card]
  let Gker2 : Finset G := Finset.univ.filter
    (fun U => planePrefixProj p r hr16 (U d₁) = 0 ∧ planePrefixProj p r hr16 (U d₂) = 0)
  have hcardGker2 : Gker2.card = (p ^ (32 - 2 * r) - 1) * (p ^ (32 - 2 * r) - p) * c2 := by
    have hpart : Gker2.card = Finset.sum IndKr (fun q => (fib2 q).card) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext U
        simp only [Gker2, IndKr, Kr, fib2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · intro hU
          exact ⟨(U d₁, U d₂), ⟨⟨hU.1, hU.2⟩, hU_indep U⟩, rfl, rfl⟩
        · rintro ⟨q, ⟨⟨hq1, hq2⟩, hind⟩, hU1, hU2⟩
          rw [hU1, hU2]
          exact ⟨hq1, hq2⟩
      · intro q₁ hq₁ q₂ hq₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro U hU₁ hU₂
        simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
        exact hne (Prod.ext (hU₁.1.symm.trans hU₂.1) (hU₁.2.symm.trans hU₂.2))
    rw [hpart]
    have hsum : Finset.sum IndKr (fun q => (fib2 q).card) = Finset.sum IndKr (fun q => c2) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [IndKr, Finset.mem_filter] at hq
      exact hc2_eq q hq.2.1 hq.2.2
    rw [hsum, Finset.sum_const, smul_eq_mul, hIndKr_card]
  have hncard_num : Set.ncard (Set.ofPred (fun (U : G) => planePrefixProj p r hr16 (U d₁) = 0 ∧ planePrefixProj p r hr16 (U d₂) = 0)) = Gker2.card := by
    rw [← Set.ncard_coe_finset Gker2]
    congr 1
    ext U
    simp [Gker2]
  have hncard_den : Set.ncard (Set.univ : Set G) = Fintype.card G := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hncard_num, hncard_den, hcardGker2, hcardG]
  -- Cancel c2 and bound the exact ratio by 1 / p^(4 * r).
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h1le : 1 ≤ p ^ (32 - 2 * r) := Nat.one_le_pow (32 - 2 * r) p hp.pos
  have hple : p ≤ p ^ (32 - 2 * r) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (32 - 2 * r) := Nat.pow_le_pow_right hp.pos (by omega)
  have h1le32 : 1 ≤ p ^ 32 := Nat.one_le_pow 32 p hp.pos
  have hple32 : p ≤ p ^ 32 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 32 := Nat.pow_le_pow_right hp.pos (by omega)
  have hc2_ne : (c2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc2_pos)
  push_cast [Nat.cast_sub h1le, Nat.cast_sub hple, Nat.cast_sub h1le32, Nat.cast_sub hple32]
  have hden1 : (0 : ℝ) < (p : ℝ) ^ 32 - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ 32 := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by norm_num)
    linarith
  have hden2 : (0 : ℝ) < (p : ℝ) ^ 32 - (p : ℝ) := by
    have : (p : ℝ) ^ 1 < (p : ℝ) ^ 32 := pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt) (by norm_num)
    rw [pow_one] at this
    linarith
  have hcancel :
      (((p : ℝ) ^ (32 - 2 * r) - 1) * ((p : ℝ) ^ (32 - 2 * r) - (p : ℝ)) * (c2 : ℝ)) /
      (((p : ℝ) ^ 32 - 1) * ((p : ℝ) ^ 32 - (p : ℝ)) * (c2 : ℝ)) =
      (((p : ℝ) ^ (32 - 2 * r) - 1) * ((p : ℝ) ^ (32 - 2 * r) - (p : ℝ))) /
      (((p : ℝ) ^ 32 - 1) * ((p : ℝ) ^ 32 - (p : ℝ))) := by
    field_simp [hc2_ne]
  rw [hcancel]
  rw [div_le_div_iff₀ (mul_pos hden1 hden2) (pow_pos hp_pos (4 * r)), one_mul]
  have hpow_add : (p : ℝ) ^ (32 - 2 * r) * (p : ℝ) ^ (2 * r) = (p : ℝ) ^ 32 := by
    rw [← pow_add]
    congr 1
    omega
  have hp2r_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * r) := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hf1 : ((p : ℝ) ^ (32 - 2 * r) - 1) * (p : ℝ) ^ (2 * r) ≤ (p : ℝ) ^ 32 - 1 := by
    have : ((p : ℝ) ^ (32 - 2 * r) - 1) * (p : ℝ) ^ (2 * r) = (p : ℝ) ^ 32 - (p : ℝ) ^ (2 * r) := by
      rw [sub_mul, hpow_add, one_mul]
    linarith
  have hf2 : ((p : ℝ) ^ (32 - 2 * r) - (p : ℝ)) * (p : ℝ) ^ (2 * r) ≤ (p : ℝ) ^ 32 - (p : ℝ) := by
    have : ((p : ℝ) ^ (32 - 2 * r) - (p : ℝ)) * (p : ℝ) ^ (2 * r) = (p : ℝ) ^ 32 - (p : ℝ) * (p : ℝ) ^ (2 * r) := by
      rw [sub_mul, hpow_add]
    have hpmul : (p : ℝ) ≤ (p : ℝ) * (p : ℝ) ^ (2 * r) := by nlinarith
    linarith
  have h4r : (p : ℝ) ^ (4 * r) = (p : ℝ) ^ (2 * r) * (p : ℝ) ^ (2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hnn2 : (0 : ℝ) ≤ ((p : ℝ) ^ (32 - 2 * r) - (p : ℝ)) * (p : ℝ) ^ (2 * r) := by
    have hpr : (p : ℝ) ≤ (p : ℝ) ^ (32 - 2 * r) := by exact_mod_cast hple
    nlinarith
  calc
    ((p : ℝ) ^ (32 - 2 * r) - 1) * ((p : ℝ) ^ (32 - 2 * r) - (p : ℝ)) * (p : ℝ) ^ (4 * r)
        = (((p : ℝ) ^ (32 - 2 * r) - 1) * (p : ℝ) ^ (2 * r)) * (((p : ℝ) ^ (32 - 2 * r) - (p : ℝ)) * (p : ℝ) ^ (2 * r)) := by
          rw [h4r]; ring
    _ ≤ ((p : ℝ) ^ 32 - 1) * ((p : ℝ) ^ 32 - (p : ℝ)) :=
          mul_le_mul hf1 hf2 hnn2 (le_of_lt hden1)

/-- For a prime p, r ≤ 16, and any nonzero vector d in (Fin 16 → (ZMod p)²), the fraction of linear
automorphisms U sending d into the r-plane prefix kernel equals (p^(32 - 2r) - 1) / (p^32 - 1). -/
theorem gl_prefixKernel_pair_prob :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), ∀ (hr : r ≤ (16 : ℕ)), ∀ (d : Fin 16 →
      Prod (ZMod p) (ZMod p)), d ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) →
      (Set.ncard (Set.ofPred (fun (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))) => planePrefixProj p r hr (U d) =
      (0 : Fin r → Prod (ZMod p) (ZMod p)))) : ℝ) / (Set.ncard (Set.univ : Set (LinearEquiv (RingHom.id
      (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)))) : ℝ) = ((p : ℝ) ^ (32 - 2 * r) - (1 : ℝ)) / ((p : ℝ) ^ (32 : ℕ) -
      (1 : ℝ)) := by
  intro p hp r hr d hd
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let G := LinearEquiv (RingHom.id (ZMod p)) V V
  have hGfin : Finite G := Finite.of_injective (fun (U : G) => (U : V → V)) DFunLike.coe_injective
  let : Fintype G := Fintype.ofFinite G
  have hcardV : Fintype.card V = p ^ 32 := by
    have h1 : Fintype.card V = (p * p) ^ 16 := by
      simp [V, Fintype.card_prod, ZMod.card]
    rw [h1]
    ring
  let Kr : Finset V := Finset.univ.filter (fun v => planePrefixProj p r hr v = 0)
  have hcardKr : Kr.card = p ^ (32 - 2 * r) := by
    have h1 := planePrefixKernel_ncard p hp r hr
    rw [← Set.ncard_coe_finset Kr]
    have heq : (Kr : Set V) = Set.ofPred (fun v => planePrefixProj p r hr v = 0) := by
      ext v
      simp only [Kr, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    rw [heq]
    exact h1
  -- All nonzero target fibers {U ∈ G | U d = v} have equal cardinality c1.
  let fib : V → Finset G := fun v => Finset.univ.filter (fun U => U d = v)
  let c1 : ℕ := (fib d).card
  have hc1_eq : ∀ (v : V), v ≠ 0 → (fib v).card = c1 := by
    intro v hv
    obtain ⟨A, hA⟩ := linearEquiv_exists_map_nonzero p hp d v hd hv
    have hbij : (fib d).card = (fib v).card := by
      apply Finset.card_bij (fun U hU => U.trans A)
      · intro U hU
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
        change A (U d) = v
        rw [hU, hA]
      · intro U₁ hU₁ U₂ hU₂ heq
        apply LinearEquiv.ext
        intro x
        exact A.injective (LinearEquiv.congr_fun heq x)
      · intro U hU
        have hmem : U.trans A.symm ∈ fib d := by
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
          change A.symm (U d) = d
          rw [hU, ← hA, LinearEquiv.symm_apply_apply]
        use U.trans A.symm, hmem
        apply LinearEquiv.ext
        intro x
        change A (A.symm (U x)) = U x
        exact LinearEquiv.apply_symm_apply A (U x)
    exact hbij.symm
  have hc1_pos : 0 < c1 := by
    apply Finset.card_pos.mpr
    use LinearEquiv.refl (ZMod p) V
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  let Vnz : Finset V := Finset.univ.filter (fun v => v ≠ 0)
  have hcardVnz : Vnz.card = p ^ 32 - 1 := by
    have hsub : Vnz = Finset.univ.erase (0 : V) := by
      ext v
      simp [Vnz]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ (0 : V)), Finset.card_univ, hcardV]
  have hcardG : Fintype.card G = (p ^ 32 - 1) * c1 := by
    have hpart : (Finset.univ : Finset G).card = Finset.sum Vnz (fun v => (fib v).card) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext U
        simp only [Finset.mem_univ, Finset.mem_biUnion, Vnz, fib, Finset.mem_filter, true_and, true_iff]
        use U d
        constructor
        · intro h0
          have h1 : U d = U 0 := by rw [h0, LinearEquiv.map_zero]
          exact hd (U.injective h1)
        · rfl
      · intro v₁ hv₁ v₂ hv₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro U hU₁ hU₂
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
        exact hne (hU₁.symm.trans hU₂)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    have hsum : Finset.sum Vnz (fun v => (fib v).card) = Finset.sum Vnz (fun v => c1) := by
      apply Finset.sum_congr rfl
      intro v hv
      simp only [Vnz, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hc1_eq v hv
    rw [hsum, Finset.sum_const, smul_eq_mul, hcardVnz]
  let Krnz : Finset V := Kr.filter (fun v => v ≠ 0)
  have h0_mem_Kr : (0 : V) ∈ Kr := by
    simp only [Kr, Finset.mem_filter, Finset.mem_univ, true_and]
    funext t
    rfl
  have hcardKrnz : Krnz.card = p ^ (32 - 2 * r) - 1 := by
    have hsub : Krnz = Kr.erase (0 : V) := by
      ext v
      simp [Krnz, and_comm]
    rw [hsub, Finset.card_erase_of_mem h0_mem_Kr, hcardKr]
  let Gker : Finset G := Finset.univ.filter (fun U => planePrefixProj p r hr (U d) = 0)
  have hcardGker : Gker.card = (p ^ (32 - 2 * r) - 1) * c1 := by
    have hpart : Gker.card = Finset.sum Krnz (fun v => (fib v).card) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext U
        simp only [Gker, Krnz, Kr, fib, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hU
          use U d
          constructor
          · constructor
            · exact hU
            · intro h0
              have h1 : U d = U 0 := by rw [h0, LinearEquiv.map_zero]
              exact hd (U.injective h1)
          · rfl
        · rintro ⟨v, ⟨hv, hvnz⟩, hUd⟩
          rw [hUd]
          exact hv
      · intro v₁ hv₁ v₂ hv₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro U hU₁ hU₂
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
        exact hne (hU₁.symm.trans hU₂)
    rw [hpart]
    have hsum : Finset.sum Krnz (fun v => (fib v).card) = Finset.sum Krnz (fun v => c1) := by
      apply Finset.sum_congr rfl
      intro v hv
      simp only [Krnz, Finset.mem_filter] at hv
      exact hc1_eq v hv.2
    rw [hsum, Finset.sum_const, smul_eq_mul, hcardKrnz]
  have hncard_num : Set.ncard (Set.ofPred (fun (U : G) => planePrefixProj p r hr (U d) = 0)) = Gker.card := by
    rw [← Set.ncard_coe_finset Gker]
    congr 1
    ext U
    simp [Gker]
  have hncard_den : Set.ncard (Set.univ : Set G) = Fintype.card G := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hncard_num, hncard_den, hcardGker, hcardG]
  have hp1 : 1 ≤ p ^ (32 - 2 * r) := Nat.one_le_pow (32 - 2 * r) p hp.pos
  have hp2 : 1 ≤ p ^ 32 := Nat.one_le_pow 32 p hp.pos
  have hc1_ne : (c1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc1_pos)
  push_cast [Nat.cast_sub hp1, Nat.cast_sub hp2]
  field_simp [hc1_ne]

/-- For a prime p, r ≤ 13, and a nonnegative weight w of total mass at most C * p^16, the uniform
average over linear automorphisms U of the non-collinear triple mass planeNoncollinearTripleMass is
at most C^3 * p^48 / p^(4r). -/
theorem planeNoncollinearTripleMass_avg_le :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), ∀ (hr : r ≤ (13 : ℕ)), ∀ (C : ℝ), (0 : ℝ) ≤ C → ∀ (w : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x) →
      finsum w ≤ C * ((p : ℝ) ^ (16 : ℕ)) → finsum (fun (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))) =>
      planeNoncollinearTripleMass p r (Nat.le_trans hr (Nat.le_add_right (13 : ℕ) (3 : ℕ))) w U) /
      (Set.ncard (Set.univ : Set (LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)))) : ℝ) ≤
      C ^ (3 : ℕ) * ((p : ℝ) ^ (48 : ℕ)) / ((p : ℝ) ^ (4 * r)) := by
  intro p hp r hr C hC w hw hsumw
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr16 : r ≤ 16 := Nat.le_trans hr (Nat.le_add_right 13 3)
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let G := LinearEquiv (RingHom.id (ZMod p)) V V
  have hGfin : Finite G := Finite.of_injective (fun (U : G) => (U : V → V)) DFunLike.coe_injective
  let : Fintype G := Fintype.ofFinite G
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl (ZMod p) V⟩
  have hncardG : Set.ncard (Set.univ : Set G) = Fintype.card G := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hncardG, finsum_eq_sum_of_fintype]
  have hunfold : ∀ (U : G), planeNoncollinearTripleMass p r hr16 w U =
      Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z =>
          if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
             planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
             planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
          then w x * w y * w z else 0))) := by
    intro U
    unfold planeNoncollinearTripleMass
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro x hx
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro y hy
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
        planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
        planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
    · rw [Set.indicator_of_mem h, ite_eq_left h]
    · rw [Set.indicator_of_notMem h, ite_eq_right h]
  simp_rw [hunfold]
  rw [Finset.sum_comm, Finset.sum_div]
  -- Swap the U-average inside each triple (x, y, z) and apply gl_prefixKernel_indep_pair_prob.
  have hterm_le : ∀ (x : V),
      (Finset.sum (Finset.univ : Finset G) (fun U => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z =>
          if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
             planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
             planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
          then w x * w y * w z else 0))) / (Fintype.card G : ℝ)) ≤
      Finset.sum (Finset.univ : Finset V) (fun y => Finset.sum (Finset.univ : Finset V) (fun z =>
        ((1 : ℝ) / ((p : ℝ) ^ (4 * r))) * (w x * w y * w z))) := by
    intro x
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_le_sum
    intro y hy
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_le_sum
    intro z hz
    have hwxyz : 0 ≤ w x * w y * w z := mul_nonneg (mul_nonneg (hw x) (hw y)) (hw z)
    by_cases hnc : y ≠ x ∧ ∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)
    · have hd1 : y - x ≠ 0 := sub_ne_zero.mpr hnc.1
      have hd2 : ∀ (t : ZMod p), z - x ≠ SMul.smul t (y - x) := by
        intro t ht
        apply hnc.2 t
        exact eq_add_of_sub_eq' ht
      have hprob := gl_prefixKernel_indep_pair_prob p hp r hr (y - x) (z - x) hd1 hd2
      have hlin_iff : ∀ (U : G),
          (y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
            planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
            planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)) ↔
          (planePrefixProj p r hr16 (U (y - x)) = 0 ∧ planePrefixProj p r hr16 (U (z - x)) = 0) := by
        intro U
        have hly : planePrefixProj p r hr16 (U (y - x)) = planePrefixProj p r hr16 (U y) - planePrefixProj p r hr16 (U x) := by
          funext t; simp only [planePrefixProj, map_sub]; rfl
        have hlz : planePrefixProj p r hr16 (U (z - x)) = planePrefixProj p r hr16 (U z) - planePrefixProj p r hr16 (U x) := by
          funext t; simp only [planePrefixProj, map_sub]; rfl
        rw [hly, hlz, sub_eq_zero, sub_eq_zero]
        exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hnc.1, hnc.2, h.1, h.2⟩⟩
      have hsum_eq : Finset.sum (Finset.univ : Finset G) (fun U =>
          if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
             planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
             planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
          then w x * w y * w z else 0) =
          (Set.ncard (Set.ofPred (fun (U : G) => planePrefixProj p r hr16 (U (y - x)) = 0 ∧ planePrefixProj p r hr16 (U (z - x)) = 0)) : ℝ) * (w x * w y * w z) := by
        have hcongr : ∀ (U : G),
            (if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
                planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
                planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
             then w x * w y * w z else 0) =
            (if planePrefixProj p r hr16 (U (y - x)) = 0 ∧ planePrefixProj p r hr16 (U (z - x)) = 0
             then w x * w y * w z else 0) := by
          intro U
          by_cases h : planePrefixProj p r hr16 (U (y - x)) = 0 ∧ planePrefixProj p r hr16 (U (z - x)) = 0
          · rw [ite_eq_left ((hlin_iff U).mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt (hlin_iff U).mp h), ite_eq_right h]
        simp_rw [hcongr]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [← Set.ncard_coe_finset]
        congr 1
        ext U
        simp
      rw [hsum_eq, mul_div_right_comm, ← hncardG]
      exact mul_le_mul_of_nonneg_right hprob hwxyz
    · have hzero : Finset.sum (Finset.univ : Finset G) (fun U =>
          if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
             planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
             planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
          then w x * w y * w z else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro U hU
        have hnot : ¬(y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
            planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
            planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)) := by
          intro h
          exact hnc ⟨h.1, h.2.1⟩
        exact ite_eq_right hnot
      rw [hzero, zero_div]
      exact mul_nonneg (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) (4 * r))) hwxyz
  have h1 : Finset.sum (Finset.univ : Finset V) (fun x =>
      Finset.sum (Finset.univ : Finset G) (fun U => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z =>
          if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
             planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
             planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
          then w x * w y * w z else 0))) / (Fintype.card G : ℝ)) ≤
      Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z => ((1 : ℝ) / ((p : ℝ) ^ (4 * r))) * (w x * w y * w z)))) :=
    Finset.sum_le_sum (fun x hx => hterm_le x)
  have hM_eq : Finset.sum (Finset.univ : Finset V) w = finsum w := (finsum_eq_sum_of_fintype w).symm
  have htriple : Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
      Finset.sum (Finset.univ : Finset V) (fun z => ((1 : ℝ) / ((p : ℝ) ^ (4 * r))) * (w x * w y * w z)))) =
      (finsum w) ^ 3 / ((p : ℝ) ^ (4 * r)) := by
    have hprod : Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z => w x * w y * w z))) = (Finset.sum (Finset.univ : Finset V) w) ^ 3 := by
      have hinner : ∀ x y : V, Finset.sum (Finset.univ : Finset V) (fun z => w x * w y * w z) =
          (w x * w y) * Finset.sum (Finset.univ : Finset V) w :=
        fun x y => (Finset.mul_sum (Finset.univ : Finset V) w (w x * w y)).symm
      simp_rw [hinner, ← Finset.sum_mul]
      have hmid : ∀ x : V, Finset.sum (Finset.univ : Finset V) (fun y => w x * w y) =
          w x * Finset.sum (Finset.univ : Finset V) w :=
        fun x => (Finset.mul_sum (Finset.univ : Finset V) w (w x)).symm
      simp_rw [hmid, ← Finset.sum_mul]
      ring
    have hpull : Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z => ((1 : ℝ) / ((p : ℝ) ^ (4 * r))) * (w x * w y * w z)))) =
        ((1 : ℝ) / ((p : ℝ) ^ (4 * r))) * Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
        Finset.sum (Finset.univ : Finset V) (fun z => w x * w y * w z))) := by
      simp_rw [← Finset.mul_sum]
    rw [hpull, hprod, hM_eq]
    ring
  have hM_nn : 0 ≤ finsum w := by
    rw [← hM_eq]
    exact Finset.sum_nonneg (fun x hx => hw x)
  have hpow3 : (finsum w) ^ 3 ≤ C ^ 3 * (p : ℝ) ^ 48 := by
    calc (finsum w) ^ 3 ≤ (C * (p : ℝ) ^ 16) ^ 3 := pow_le_pow_left₀ hM_nn hsumw 3
      _ = C ^ 3 * (p : ℝ) ^ 48 := by ring
  calc Finset.sum (Finset.univ : Finset V) (fun x =>
        Finset.sum (Finset.univ : Finset G) (fun U => Finset.sum (Finset.univ : Finset V) (fun y =>
          Finset.sum (Finset.univ : Finset V) (fun z =>
            if y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
               planePrefixProj p r hr16 (U y) = planePrefixProj p r hr16 (U x) ∧
               planePrefixProj p r hr16 (U z) = planePrefixProj p r hr16 (U x)
            then w x * w y * w z else 0))) / (Fintype.card G : ℝ))
      ≤ (finsum w) ^ 3 / ((p : ℝ) ^ (4 * r)) := by rw [← htriple]; exact h1
    _ ≤ C ^ 3 * (p : ℝ) ^ 48 / ((p : ℝ) ^ (4 * r)) :=
        div_le_div_of_nonneg_right hpow3 (pow_nonneg (Nat.cast_nonneg p) (4 * r))

/-- For a prime p, 1 ≤ r ≤ 16, and a weight w ∈ [0, C] of total mass at most C * p^16, the uniform
average over linear automorphisms U of the centered r-plane fiber variance planeFiberVar is at most
C^2 * p^16. -/
theorem planeFiberVar_avg_le :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), (1 : ℕ) ≤ r → ∀ (hr : r ≤ (16 : ℕ)), ∀ (C : ℝ), (0 : ℝ) ≤ C →
      ∀ (w : (Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x ∧ w x ≤ C) → finsum w ≤ C * ((p : ℝ) ^ (16 : ℕ)) →
      finsum (fun (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))) => planeFiberVar p r hr w U) / (Set.ncard (Set.univ : Set (LinearEquiv
      (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)))) : ℝ) ≤ C ^ (2 : ℕ) * ((p : ℝ) ^ (16 : ℕ)) := by
  intro p hp r hr1 hr C hC w hw hsumw
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let G := LinearEquiv (RingHom.id (ZMod p)) V V
  have hGfin : Finite G := Finite.of_injective (fun (U : G) => (U : V → V)) DFunLike.coe_injective
  let : Fintype G := Fintype.ofFinite G
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl (ZMod p) V⟩
  have hncardG : Set.ncard (Set.univ : Set G) = Fintype.card G := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hncardG, finsum_eq_sum_of_fintype]
  let M : ℝ := Finset.sum (Finset.univ : Finset V) w
  have hM_eq : finsum w = M := finsum_eq_sum_of_fintype w
  let Q : ℝ := (p : ℝ) ^ (2 * r)
  have hcardA : (Fintype.card (Fin r → Prod (ZMod p) (ZMod p)) : ℝ) = Q := by
    have h1 : Fintype.card (Fin r → Prod (ZMod p) (ZMod p)) = (p * p) ^ r := by
      simp [Fintype.card_prod, ZMod.card]
    rw [h1, ← pow_two, ← pow_mul]
    push_cast
    rfl
  have hQ_pos : (0 : ℝ) < Q := pow_pos (Nat.cast_pos.mpr hp.pos) (2 * r)
  -- Expand planeFiberVar into pairwise collision counts minus M^2 / Q.
  have hvar_eq : ∀ (U : G), planeFiberVar p r hr w U =
      Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V)
        (fun y => if planePrefixProj p r hr (U (y - x)) = 0 then w x * w y else 0)) - M ^ 2 / Q := by
    intro U
    unfold planeFiberVar
    rw [finsum_eq_sum_of_fintype, hM_eq]
    have hsum_fib : Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p)))
        (fun a => planeFiberMass p r hr w U a) = M := by
      have h1 : ∀ a, planeFiberMass p r hr w U a =
          Finset.sum (Finset.univ : Finset V) (fun x => if planePrefixProj p r hr (U x) = a then w x else 0) := by
        intro a
        unfold planeFiberMass
        rw [finsum_eq_sum_of_fintype]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : planePrefixProj p r hr (U x) = a
        · rw [Set.indicator_of_mem h, ite_eq_left h]
        · rw [Set.indicator_of_notMem h, ite_eq_right h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_ite_eq]
      simp
    have hsum_sq : Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p)))
        (fun a => (planeFiberMass p r hr w U a) ^ 2) =
        Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V)
          (fun y => if planePrefixProj p r hr (U (y - x)) = 0 then w x * w y else 0)) := by
      have h1 : ∀ a, (planeFiberMass p r hr w U a) ^ 2 =
          Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V)
            (fun y => if planePrefixProj p r hr (U x) = a ∧ planePrefixProj p r hr (U y) = a then w x * w y else 0)) := by
        intro a
        rw [sq]
        have hf : planeFiberMass p r hr w U a =
            Finset.sum (Finset.univ : Finset V) (fun x => if planePrefixProj p r hr (U x) = a then w x else 0) := by
          unfold planeFiberMass
          rw [finsum_eq_sum_of_fintype]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : planePrefixProj p r hr (U x) = a
          · rw [Set.indicator_of_mem h, ite_eq_left h]
          · rw [Set.indicator_of_notMem h, ite_eq_right h]
        rw [hf, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hx' : planePrefixProj p r hr (U x) = a <;> by_cases hy' : planePrefixProj p r hr (U y) = a <;> simp [hx', hy']
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      have heq_iff : planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) ↔ planePrefixProj p r hr (U (y - x)) = 0 := by
        have hlin : planePrefixProj p r hr (U (y - x)) = planePrefixProj p r hr (U y) - planePrefixProj p r hr (U x) := by
          funext t
          simp only [planePrefixProj, map_sub]
          rfl
        rw [hlin, sub_eq_zero]
      have hstep : Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p)))
          (fun a => if planePrefixProj p r hr (U x) = a ∧ planePrefixProj p r hr (U y) = a then w x * w y else 0) =
          if planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) then w x * w y else 0 := by
        by_cases hxy : planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x)
        · rw [ite_eq_left hxy]
          have hcongr : ∀ a, (if planePrefixProj p r hr (U x) = a ∧ planePrefixProj p r hr (U y) = a then w x * w y else 0) =
              (if planePrefixProj p r hr (U x) = a then w x * w y else 0) := by
            intro a
            rw [hxy]
            simp
          simp_rw [hcongr]
          rw [Finset.sum_ite_eq]
          simp
        · rw [ite_eq_right hxy]
          apply Finset.sum_eq_zero
          intro a ha
          have hnot : ¬(planePrefixProj p r hr (U x) = a ∧ planePrefixProj p r hr (U y) = a) := by
            rintro ⟨h1, h2⟩
            exact hxy (h2.trans h1.symm)
          exact ite_eq_right hnot
      rw [hstep]
      by_cases hxy : planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x)
      · rw [ite_eq_left hxy, ite_eq_left (heq_iff.mp hxy)]
      · rw [ite_eq_right hxy, ite_eq_right (mt heq_iff.mpr hxy)]
    have hexpand : Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p)))
        (fun a => (planeFiberMass p r hr w U a - M / Q) ^ 2) =
        Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p))) (fun a => (planeFiberMass p r hr w U a) ^ 2) -
        2 * (M / Q) * Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p))) (fun a => planeFiberMass p r hr w U a) +
        Finset.sum (Finset.univ : Finset (Fin r → Prod (ZMod p) (ZMod p))) (fun a => (M / Q) ^ 2) := by
      have hterm : ∀ a, (planeFiberMass p r hr w U a - M / Q) ^ 2 =
          (planeFiberMass p r hr w U a) ^ 2 - 2 * (M / Q) * planeFiberMass p r hr w U a + (M / Q) ^ 2 := by
        intro a; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand, hsum_sq, hsum_fib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA]
    have hQne : Q ≠ 0 := ne_of_gt hQ_pos
    field_simp [hQne]
    ring
  simp_rw [hvar_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div]
  have hconst_div : (Fintype.card G : ℝ) * (M ^ 2 / Q) / (Fintype.card G : ℝ) = M ^ 2 / Q := by
    field_simp [ne_of_gt hGpos]
  rw [hconst_div]
  -- Average over U ∈ G via gl_prefixKernel_pair_prob.
  let alpha : ℝ := ((p : ℝ) ^ (32 - 2 * r) - 1) / ((p : ℝ) ^ 32 - 1)
  have hswap : Finset.sum (Finset.univ : Finset G) (fun U => Finset.sum (Finset.univ : Finset V) (fun x =>
        Finset.sum (Finset.univ : Finset V) (fun y => if planePrefixProj p r hr (U (y - x)) = 0 then w x * w y else 0))) /
      (Fintype.card G : ℝ) =
      Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
        if y = x then w x * w y else alpha * (w x * w y))) := by
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hxy : y = x
    · rw [ite_eq_left hxy]
      have h0 : ∀ U : G, planePrefixProj p r hr (U (y - x)) = 0 := by
        intro U
        rw [hxy, sub_self, LinearEquiv.map_zero]
        funext t
        rfl
      have hsum : Finset.sum (Finset.univ : Finset G) (fun U => if planePrefixProj p r hr (U (y - x)) = 0 then w x * w y else 0) =
          (Fintype.card G : ℝ) * (w x * w y) := by
        rw [Finset.sum_congr rfl (fun U hU => ite_eq_left (h0 U)), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum]
      field_simp [ne_of_gt hGpos]
    · rw [ite_eq_right hxy]
      have hdiff : y - x ≠ 0 := sub_ne_zero.mpr hxy
      have hprob := gl_prefixKernel_pair_prob p hp r hr (y - x) hdiff
      have hcount : Finset.sum (Finset.univ : Finset G) (fun U => if planePrefixProj p r hr (U (y - x)) = 0 then w x * w y else 0) =
          (Set.ncard (Set.ofPred (fun (U : G) => planePrefixProj p r hr (U (y - x)) = 0)) : ℝ) * (w x * w y) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [← Set.ncard_coe_finset]
        congr 1
        ext U
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hcount, mul_div_right_comm, ← hncardG, hprob]
  rw [hswap]
  -- Simplify to (1 - alpha) * ∑ w^2 + (alpha - 1 / Q) * M^2; the M^2 term is nonpositive.
  have hdiag_split : Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
      if y = x then w x * w y else alpha * (w x * w y))) =
      (1 - alpha) * Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2) + alpha * M ^ 2 := by
    have hterm : ∀ x y : V, (if y = x then w x * w y else alpha * (w x * w y)) =
        alpha * (w x * w y) + if y = x then (1 - alpha) * (w x * w y) else 0 := by
      intro x y
      by_cases h : y = x
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp_rw [hterm]
    simp_rw [Finset.sum_add_distrib]
    have h1 : Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y => alpha * (w x * w y))) =
        alpha * M ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sq]
    have h2 : Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y => if y = x then (1 - alpha) * (w x * w y) else 0)) =
        (1 - alpha) * Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2) := by
      have hinner : ∀ x : V, Finset.sum (Finset.univ : Finset V) (fun y => if y = x then (1 - alpha) * (w x * w y) else 0) =
          (1 - alpha) * w x ^ 2 := by
        intro x
        rw [Finset.sum_ite_eq']
        simp [sq]
      simp_rw [hinner, ← Finset.mul_sum]
    rw [h1, h2, add_comm]
  rw [hdiag_split]
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ 32 - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ 32 := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by norm_num)
    linarith
  have halpha_nn : 0 ≤ alpha := by
    have hnum_nn : (0 : ℝ) ≤ (p : ℝ) ^ (32 - 2 * r) - 1 := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (32 - 2 * r) := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
      linarith
    exact div_nonneg hnum_nn (le_of_lt hden_pos)
  have halpha_le : alpha ≤ 1 / Q := by
    dsimp only [alpha, Q]
    rw [div_le_div_iff₀ hden_pos hQ_pos, one_mul]
    have hpow_add : (p : ℝ) ^ (32 - 2 * r) * (p : ℝ) ^ (2 * r) = (p : ℝ) ^ 32 := by
      rw [← pow_add]
      congr 1
      omega
    have hQ_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * r) := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have : ((p : ℝ) ^ (32 - 2 * r) - 1) * (p : ℝ) ^ (2 * r) = (p : ℝ) ^ 32 - (p : ℝ) ^ (2 * r) := by
      rw [sub_mul, hpow_add, one_mul]
    linarith
  have hsum_sq_nn : 0 ≤ Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2) :=
    Finset.sum_nonneg (fun x hx => sq_nonneg (w x))
  have hsum_sq_le : Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2) ≤ C ^ 2 * (p : ℝ) ^ 16 := by
    calc Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2)
        ≤ Finset.sum (Finset.univ : Finset V) (fun x => C * w x) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hw x).2 (hw x).1
      _ = C * M := by rw [← Finset.mul_sum]
      _ ≤ C * (C * (p : ℝ) ^ 16) := by
          rw [← hM_eq]
          exact mul_le_mul_of_nonneg_left hsumw hC
      _ = C ^ 2 * (p : ℝ) ^ 16 := by ring
  have hM2_term : alpha * M ^ 2 - M ^ 2 / Q ≤ 0 := by
    have : alpha * M ^ 2 - M ^ 2 / Q = (alpha - 1 / Q) * M ^ 2 := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr halpha_le) (sq_nonneg M)
  have h1m_term : (1 - alpha) * Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2) ≤
      Finset.sum (Finset.univ : Finset V) (fun x => w x ^ 2) := by
    nlinarith
  linarith

/-- For a prime p with log p ≥ 1 and 10 C^3 (log p)^6 < p^4 and at most (log p)^6 nonnegative
weights bounded by C with mass at most C * p^16, there exists one linear automorphism U
simultaneously bounding the 5-plane fiber variance and all r-plane non-collinear triple masses for r
= 6, ..., 13. -/
theorem exists_good_linearEquiv :
    ∀ (p : ℕ), Nat.Prime p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (1 : ℝ) ≤ Real.log (p : ℝ) →
      (10 : ℝ) * (C ^ (3 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) < (p : ℝ) ^ (4 : ℕ) →
      ∀ (k : ℕ), (k : ℝ) ≤ (Real.log (p : ℝ)) ^ (6 : ℕ) → ∀ (W : Fin k → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (j : Fin k), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ W j x ∧ W j x ≤ C) ∧ finsum (W j) ≤ C * ((p : ℝ) ^ (16 : ℕ))) →
      ∃ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), ∀ (j : Fin k), planeFiberVar p (5 : ℕ) (Nat.le_add_right (5 : ℕ)
      (11 : ℕ)) (W j) U ≤ (10 : ℝ) * (C ^ (2 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^
      (16 : ℕ)) ∧ (∀ (r : ℕ), (6 : ℕ) ≤ r → r ≤ (12 : ℕ) →
      ∀ (hr : r ≤ (16 : ℕ)), planeNoncollinearTripleMass p r hr (W j) U ≤
      (10 : ℝ) * (C ^ (3 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^ (48 - 4 * r))) ∧
      planeNoncollinearTripleMass p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) (W j) U ≤ (1 : ℝ) := by
  intro p hp C hC hlog hthresh k hk W hW
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let G := LinearEquiv (RingHom.id (ZMod p)) V V
  have hGfin : Finite G := Finite.of_injective (fun (U : G) => (U : V → V)) DFunLike.coe_injective
  let : Fintype G := Fintype.ofFinite G
  let N : ℕ := Fintype.card G
  have hNpos_nat : 0 < N := Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl (ZMod p) V⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  let eG : Fin N ≃ G := (Fintype.equivFin G).symm
  let wu : Fin N → ℝ := fun i => (1 : ℝ) / (N : ℝ)
  have hwu_nn : ∀ (i : Fin N), (0 : ℝ) ≤ wu i := fun i => div_nonneg zero_le_one (le_of_lt hNpos)
  have hwu_sum : Finset.sum (Finset.univ : Finset (Fin N)) wu = (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hNpos]
  have hncardG : (Set.ncard (Set.univ : Set G) : ℝ) = (N : ℝ) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hCpos : (0 : ℝ) < C := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hD5_pos : (0 : ℝ) < 10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by positivity
  have hDr_pos : ∀ (r : ℕ), (0 : ℝ) < 10 * C ^ 3 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ (48 - 4 * r) := by
    intro r; positivity
  have hexp_eq : ∀ (f : G → ℝ), finExp N wu (fun i => f (eG i)) = finsum f / (Set.ncard (Set.univ : Set G) : ℝ) := by
    intro f
    unfold finExp
    rw [hncardG, finsum_eq_sum_of_fintype]
    have hbij : Finset.sum (Finset.univ : Finset (Fin N)) (fun i => wu i * f (eG i)) =
        (1 / (N : ℝ)) * Finset.sum (Finset.univ : Finset G) f := by
      rw [Finset.mul_sum]
      exact Equiv.sum_comp eG (fun U => (1 / (N : ℝ)) * f U)
    rw [hbij]
    ring
  have hV5_nn : ∀ (j : Fin k) (U : G), 0 ≤ planeFiberVar p 5 (Nat.le_add_right 5 11) (W j) U := by
    intro j U
    unfold planeFiberVar
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg (fun a ha => sq_nonneg (planeFiberMass p 5 (Nat.le_add_right 5 11) (W j) U a - finsum (W j) / (p : ℝ) ^ (2 * 5)))
  have hTr_nn : ∀ (j : Fin k) (r : ℕ) (hr : r ≤ 16) (U : G), 0 ≤ planeNoncollinearTripleMass p r hr (W j) U := by
    intro j r hr U
    unfold planeNoncollinearTripleMass
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_nonneg; intro x hx
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_nonneg; intro y hy
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_nonneg; intro z hz
    by_cases h : y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
        planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) ∧
        planePrefixProj p r hr (U z) = planePrefixProj p r hr (U x)
    · rw [Set.indicator_of_mem h]
      exact mul_nonneg (mul_nonneg ((hW j).1 x).1 ((hW j).1 y).1) ((hW j).1 z).1
    · rw [Set.indicator_of_notMem h]
  -- Define combined Markov objective Z on Fin N.
  let Z1 : G → ℝ := fun U =>
    (Finset.sum (Finset.univ : Finset (Fin k)) (fun j => planeFiberVar p 5 (Nat.le_add_right 5 11) (W j) U)) /
      (10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16)
  let Z2r : ℕ → G → ℝ := fun r U =>
    if hr : r ≤ 16 then
      (Finset.sum (Finset.univ : Finset (Fin k)) (fun j => planeNoncollinearTripleMass p r hr (W j) U)) /
        (10 * C ^ 3 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ (48 - 4 * r))
    else 0
  let Z3 : G → ℝ := fun U =>
    Finset.sum (Finset.univ : Finset (Fin k)) (fun j => planeNoncollinearTripleMass p 13 (Nat.le_add_right 13 3) (W j) U)
  let Z : Fin N → ℝ := fun i => Z1 (eG i) + Finset.sum (Finset.Icc 6 12) (fun r => Z2r r (eG i)) + Z3 (eG i)
  have hZ1_nn : ∀ U, 0 ≤ Z1 U := fun U =>
    div_nonneg (Finset.sum_nonneg (fun j hj => hV5_nn j U)) (le_of_lt hD5_pos)
  have hZ2r_nn : ∀ r U, 0 ≤ Z2r r U := by
    intro r U
    dsimp only [Z2r]
    by_cases hr : r ≤ 16
    · rw [dite_eq_left hr]
      exact div_nonneg (Finset.sum_nonneg (fun j hj => hTr_nn j r hr U)) (le_of_lt (hDr_pos r))
    · rw [dite_eq_right hr]
  have hZ3_nn : ∀ U, 0 ≤ Z3 U := fun U =>
    Finset.sum_nonneg (fun j hj => hTr_nn j 13 (Nat.le_add_right 13 3) U)
  have hZ_nn : ∀ i, 0 ≤ Z i := fun i =>
    add_nonneg (add_nonneg (hZ1_nn (eG i)) (Finset.sum_nonneg (fun r hr => hZ2r_nn r (eG i)))) (hZ3_nn (eG i))
  have hEZ1 : finExp N wu (fun i => Z1 (eG i)) ≤ (1 : ℝ) / 10 := by
    have hlin : finExp N wu (fun i => Z1 (eG i)) =
        (Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeFiberVar p 5 (Nat.le_add_right 5 11) (W j) (eG i)))) /
          (10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16) := by
      unfold finExp
      dsimp only [Z1]
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlin]
    have hsum_le : Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeFiberVar p 5 (Nat.le_add_right 5 11) (W j) (eG i))) ≤
        (k : ℝ) * (C ^ 2 * (p : ℝ) ^ 16) := by
      calc Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeFiberVar p 5 (Nat.le_add_right 5 11) (W j) (eG i)))
          ≤ Finset.sum (Finset.univ : Finset (Fin k)) (fun j => C ^ 2 * (p : ℝ) ^ 16) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [hexp_eq]
            exact planeFiberVar_avg_le p hp 5 (by norm_num) (Nat.le_add_right 5 11) C (le_of_lt hCpos) (W j) (hW j).1 (hW j).2
        _ = (k : ℝ) * (C ^ 2 * (p : ℝ) ^ 16) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ hD5_pos]
    have hle1 : (k : ℝ) * (C ^ 2 * (p : ℝ) ^ 16) ≤ (Real.log (p : ℝ)) ^ 6 * (C ^ 2 * (p : ℝ) ^ 16) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    linarith
  have hEZ2r : ∀ r ∈ Finset.Icc 6 12, finExp N wu (fun i => Z2r r (eG i)) ≤ (1 : ℝ) / 10 := by
    intro r hr_mem
    simp only [Finset.mem_Icc] at hr_mem
    have hr13 : r ≤ 13 := by omega
    have hr16 : r ≤ 16 := Nat.le_trans hr13 (Nat.le_add_right 13 3)
    have hlin : finExp N wu (fun i => Z2r r (eG i)) =
        (Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeNoncollinearTripleMass p r hr16 (W j) (eG i)))) /
          (10 * C ^ 3 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ (48 - 4 * r)) := by
      unfold finExp
      dsimp only [Z2r]
      simp_rw [dite_eq_left hr16, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlin]
    have hpow_div : (p : ℝ) ^ 48 / (p : ℝ) ^ (4 * r) = (p : ℝ) ^ (48 - 4 * r) := by
      have hadd : (48 - 4 * r) + 4 * r = 48 := by omega
      rw [div_eq_iff (ne_of_gt (pow_pos hp_pos (4 * r))), ← pow_add, hadd]
    have hsum_le : Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeNoncollinearTripleMass p r hr16 (W j) (eG i))) ≤
        (k : ℝ) * (C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) := by
      calc Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeNoncollinearTripleMass p r hr16 (W j) (eG i)))
          ≤ Finset.sum (Finset.univ : Finset (Fin k)) (fun j => C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [hexp_eq]
            have havg := planeNoncollinearTripleMass_avg_le p hp r hr13 C (le_of_lt hCpos) (W j) (fun x => ((hW j).1 x).1) (hW j).2
            rw [mul_div_assoc, hpow_div] at havg
            exact havg
        _ = (k : ℝ) * (C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ (hDr_pos r)]
    have hle1 : (k : ℝ) * (C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) ≤ (Real.log (p : ℝ)) ^ 6 * (C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    linarith
  have hEZ3 : finExp N wu (fun i => Z3 (eG i)) < (1 : ℝ) / 10 := by
    have hlin : finExp N wu (fun i => Z3 (eG i)) =
        Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeNoncollinearTripleMass p 13 (Nat.le_add_right 13 3) (W j) (eG i))) := by
      unfold finExp
      dsimp only [Z3]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlin]
    have hpow_div : C ^ 3 * (p : ℝ) ^ 48 / (p : ℝ) ^ (4 * 13) = C ^ 3 / (p : ℝ) ^ 4 := by
      have hp48 : (p : ℝ) ^ (4 * 13) = (p : ℝ) ^ 48 * (p : ℝ) ^ 4 := by ring
      rw [hp48]
      field_simp [ne_of_gt hp_pos]
    have hsum_le : Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeNoncollinearTripleMass p 13 (Nat.le_add_right 13 3) (W j) (eG i))) ≤
        (k : ℝ) * (C ^ 3 / (p : ℝ) ^ 4) := by
      calc Finset.sum (Finset.univ : Finset (Fin k)) (fun j => finExp N wu (fun i => planeNoncollinearTripleMass p 13 (Nat.le_add_right 13 3) (W j) (eG i)))
          ≤ Finset.sum (Finset.univ : Finset (Fin k)) (fun j => C ^ 3 / (p : ℝ) ^ 4) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [hexp_eq]
            have havg := planeNoncollinearTripleMass_avg_le p hp 13 (le_refl 13) C (le_of_lt hCpos) (W j) (fun x => ((hW j).1 x).1) (hW j).2
            rw [hpow_div] at havg
            exact havg
        _ = (k : ℝ) * (C ^ 3 / (p : ℝ) ^ 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle2 : (k : ℝ) * (C ^ 3 / (p : ℝ) ^ 4) ≤ (Real.log (p : ℝ)) ^ 6 * (C ^ 3 / (p : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have hlt : (Real.log (p : ℝ)) ^ 6 * (C ^ 3 / (p : ℝ) ^ 4) < (1 : ℝ) / 10 := by
      rw [mul_div_assoc', div_lt_iff₀ (pow_pos hp_pos 4)]
      linarith
    linarith
  have hEZ : finExp N wu Z < (1 : ℝ) := by
    have hsplit : finExp N wu Z =
        finExp N wu (fun i => Z1 (eG i)) +
        Finset.sum (Finset.Icc 6 12) (fun r => finExp N wu (fun i => Z2r r (eG i))) +
        finExp N wu (fun i => Z3 (eG i)) := by
      unfold finExp
      dsimp only [Z]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
    rw [hsplit]
    have hsum2 : Finset.sum (Finset.Icc 6 12) (fun r => finExp N wu (fun i => Z2r r (eG i))) ≤ (7 : ℝ) / 10 := by
      calc Finset.sum (Finset.Icc 6 12) (fun r => finExp N wu (fun i => Z2r r (eG i)))
          ≤ Finset.sum (Finset.Icc 6 12) (fun r => (1 : ℝ) / 10) := Finset.sum_le_sum hEZ2r
        _ = (7 : ℝ) / 10 := by
            rw [Finset.sum_const, Nat.card_Icc]
            norm_num
    linarith
  -- Apply finProb_markov at threshold 1 to produce a good outcome i₀ with Z i₀ < 1.
  have hmarkov : finProb N wu (fun i => (1 : ℝ) ≤ Z i) < (1 : ℝ) := by
    have hm := finProb_markov N wu hwu_nn Z hZ_nn (1 : ℝ) zero_lt_one
    rw [div_one] at hm
    exact lt_of_le_of_lt hm hEZ
  have hex : ∃ (i₀ : Fin N), Z i₀ < (1 : ℝ) := by
    by_contra hall
    push Not at hall
    have hprob1 : finProb N wu (fun i => (1 : ℝ) ≤ Z i) = (1 : ℝ) := by
      unfold finProb
      have hcongr : ∀ (i : Fin N), Set.indicator (Set.ofPred (fun i => (1 : ℝ) ≤ Z i)) wu i = wu i := by
        intro i
        have hi : i ∈ Set.ofPred (fun i => (1 : ℝ) ≤ Z i) := hall i
        exact Set.indicator_of_mem hi wu
      simp_rw [hcongr]
      exact hwu_sum
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  use eG i₀
  intro j
  have hZ1_lt : Z1 (eG i₀) ≤ 1 := by
    have h2nn : 0 ≤ Finset.sum (Finset.Icc 6 12) (fun r => Z2r r (eG i₀)) :=
      Finset.sum_nonneg (fun r hr => hZ2r_nn r (eG i₀))
    have h3nn : 0 ≤ Z3 (eG i₀) := hZ3_nn (eG i₀)
    dsimp only [Z] at hi₀
    linarith
  have hZ3_lt : Z3 (eG i₀) ≤ 1 := by
    have h1nn : 0 ≤ Z1 (eG i₀) := hZ1_nn (eG i₀)
    have h2nn : 0 ≤ Finset.sum (Finset.Icc 6 12) (fun r => Z2r r (eG i₀)) :=
      Finset.sum_nonneg (fun r hr => hZ2r_nn r (eG i₀))
    dsimp only [Z] at hi₀
    linarith
  constructor
  · have hsingle : planeFiberVar p 5 (Nat.le_add_right 5 11) (W j) (eG i₀) ≤
        Finset.sum (Finset.univ : Finset (Fin k)) (fun j' => planeFiberVar p 5 (Nat.le_add_right 5 11) (W j') (eG i₀)) :=
      Finset.single_le_sum (fun j' hj' => hV5_nn j' (eG i₀)) (Finset.mem_univ j)
    have hmul : Finset.sum (Finset.univ : Finset (Fin k)) (fun j' => planeFiberVar p 5 (Nat.le_add_right 5 11) (W j') (eG i₀)) ≤
        10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by
      dsimp only [Z1] at hZ1_lt
      rwa [div_le_one hD5_pos] at hZ1_lt
    exact le_trans hsingle hmul
  · constructor
    · intro r hr6 hr12 hr16
      have hr_mem : r ∈ Finset.Icc 6 12 := Finset.mem_Icc.mpr ⟨hr6, hr12⟩
      have hZ2_single : Z2r r (eG i₀) ≤ Finset.sum (Finset.Icc 6 12) (fun r' => Z2r r' (eG i₀)) :=
        Finset.single_le_sum (fun r' hr' => hZ2r_nn r' (eG i₀)) hr_mem
      have hZ2_le1 : Z2r r (eG i₀) ≤ 1 := by
        have h1nn : 0 ≤ Z1 (eG i₀) := hZ1_nn (eG i₀)
        have h3nn : 0 ≤ Z3 (eG i₀) := hZ3_nn (eG i₀)
        dsimp only [Z] at hi₀
        linarith
      dsimp only [Z2r] at hZ2_le1
      rw [dite_eq_left hr16, div_le_one (hDr_pos r)] at hZ2_le1
      have hsingle : planeNoncollinearTripleMass p r hr16 (W j) (eG i₀) ≤
          Finset.sum (Finset.univ : Finset (Fin k)) (fun j' => planeNoncollinearTripleMass p r hr16 (W j') (eG i₀)) :=
        Finset.single_le_sum (fun j' hj' => hTr_nn j' r hr16 (eG i₀)) (Finset.mem_univ j)
      exact le_trans hsingle hZ2_le1
    · have hsingle : planeNoncollinearTripleMass p 13 (Nat.le_add_right 13 3) (W j) (eG i₀) ≤ Z3 (eG i₀) :=
        Finset.single_le_sum (fun j' hj' => hTr_nn j' 13 (Nat.le_add_right 13 3) (eG i₀)) (Finset.mem_univ j)
      exact le_trans hsingle hZ3_lt

end Erdos66
