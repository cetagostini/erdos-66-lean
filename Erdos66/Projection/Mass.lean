module

public import Erdos66.Projection.Fibers

/-! # Concentrated fibers and the mass of short prefixes -/

@[expose] public section

namespace Erdos66

/-- The set of r-plane prefixes b whose i-th coordinate shifted by f_i of the preceding i
coordinates lies in F_i for every i < r. -/
noncomputable def planePrefixSet :
    ∀ (p : ℕ), ∀ (r : ℕ), r ≤ (16 : ℕ) → (Fin 16 → Set (Prod (ZMod p) (ZMod p))) →
      (∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)) →
      Set (Fin r → Prod (ZMod p) (ZMod p)) :=
  fun (p : ℕ) (r : ℕ) (hr : r ≤ (16 : ℕ)) (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))) (f : ∀
    (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
    Prod (ZMod p) (ZMod p)) => Set.ofPred (fun (b : Fin r →
    Prod (ZMod p) (ZMod p)) => ∀ (i : Fin r), b i - f (Fin.mk (Fin.val i) (Nat.lt_of_lt_of_le
    (Fin.isLt i) hr)) (fun (t : Fin (Fin.val i)) => b (Fin.mk (Fin.val t) (Nat.lt_trans (Fin.isLt t)
    (Fin.isLt i)))) ∈ F (Fin.mk (Fin.val i) (Nat.lt_of_lt_of_le (Fin.isLt i) hr)))

/-- The residual weight of w ∘ U⁻¹ over a 13-plane prefix fiber shifted by a whose final three
coordinates satisfy the translated constraints F₁₃, F₁₄, F₁₅ with shifts t₁₃, t₁₄, t₁₅. -/
noncomputable def planeThreeBoxMass :
    ∀ (p : ℕ), ((Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ) → LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin 16 →
      Set (Prod (ZMod p) (ZMod p))) → (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin 13 →
      Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p) → Prod (ZMod p) (ZMod p) →
      Prod (ZMod p) (ZMod p) → ℝ :=
  fun (p : ℕ) (w : (Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ) (U : LinearEquiv (RingHom.id (ZMod p))
    (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))) (F : Fin 16 →
    Set (Prod (ZMod p) (ZMod p))) (u : Fin 16 → Prod (ZMod p) (ZMod p)) (a : Fin 13 →
    Prod (ZMod p) (ZMod p)) (t₁₃ : Prod (ZMod p) (ZMod p)) (t₁₄ : Prod (ZMod p) (ZMod p)) (t₁₅ : Prod
    (ZMod p) (ZMod p)) => finsum (Set.indicator (Set.ofPred (fun (z : Fin 16 →
    Prod (ZMod p) (ZMod p)) => planePrefixProj p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) z =
    planePrefixProj p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) u - a ∧
    u (13 : Fin 16) - z (13 : Fin 16) - t₁₃ ∈ F (13 : Fin 16) ∧
    u (14 : Fin 16) - z (14 : Fin 16) - t₁₄ ∈ F (14 : Fin 16) ∧
    u (15 : Fin 16) - z (15 : Fin 16) - t₁₅ ∈ F (15 : Fin 16))) (fun (z : Fin 16 →
    Prod (ZMod p) (ZMod p)) => w (LinearEquiv.symm U z)))

/-- Summing the (r + 1)-plane fiber mass planeFiberMass over all values of the r-th plane coordinate
recovers the r-plane fiber mass. -/
theorem planeFiberMass_snoc_sum :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), ∀ (hr : r ≤ (16 : ℕ)), ∀ (hr1 : r + (1 : ℕ) ≤ (16 : ℕ)),
      ∀ (w : (Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ), ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))), ∀ (c : Fin r →
      Prod (ZMod p) (ZMod p)), finsum (fun (ar : Prod (ZMod p) (ZMod p)) =>
      planeFiberMass p (r + (1 : ℕ)) hr1 w U (Fin.snoc c ar)) = planeFiberMass p r hr w U c := by
  intro p hp r hr hr1 w U c
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let P := Prod (ZMod p) (ZMod p)
  let V := Fin 16 → P
  rw [finsum_eq_sum_of_fintype]
  have hsnoc_iff : ∀ (x : V) (ar : P),
      planePrefixProj p (r + 1) hr1 (U x) = Fin.snoc c ar ↔
      (planePrefixProj p r hr (U x) = c ∧ U x ⟨r, hr1⟩ = ar) := by
    intro x ar
    constructor
    · intro h
      constructor
      · funext t
        have ht := congrFun h ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
        simp only [planePrefixProj] at ht ⊢
        have hsn : Fin.snoc (α := fun (i : Fin (r + 1)) => P) c ar ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ = c t := by
          change Fin.snoc (α := fun (i : Fin (r + 1)) => P) c ar t.castSucc = c t
          simp only [Fin.snoc_castSucc]
        exact ht.trans hsn
      · have hlast := congrFun h (Fin.last r)
        simp only [planePrefixProj, Fin.val_last] at hlast
        have hsn : Fin.snoc (α := fun (i : Fin (r + 1)) => P) c ar (Fin.last r) = ar := by
          simp only [Fin.snoc_last]
        exact hlast.trans hsn
    · rintro ⟨hc, har⟩
      funext t
      induction t using Fin.lastCases with
      | last =>
        simp only [planePrefixProj, Fin.val_last, Fin.snoc_last]
        exact har
      | cast s =>
        simp only [planePrefixProj, Fin.val_castSucc, Fin.snoc_castSucc]
        exact congrFun hc s
  have h1 : ∀ ar : P, planeFiberMass p (r + 1) hr1 w U (Fin.snoc c ar) =
      Finset.sum (Finset.univ : Finset V) (fun x => if planePrefixProj p r hr (U x) = c ∧ U x ⟨r, hr1⟩ = ar then w x else 0) := by
    intro ar
    unfold planeFiberMass
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : planePrefixProj p r hr (U x) = c ∧ U x ⟨r, hr1⟩ = ar
    · rw [Set.indicator_of_mem ((hsnoc_iff x ar).mpr h), ite_eq_left h]
    · rw [Set.indicator_of_notMem (mt (hsnoc_iff x ar).mp h), ite_eq_right h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  unfold planeFiberMass
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hc : planePrefixProj p r hr (U x) = c
  · rw [Set.indicator_of_mem hc]
    have hcongr : ∀ ar : P, (if planePrefixProj p r hr (U x) = c ∧ U x ⟨r, hr1⟩ = ar then w x else 0) =
        (if U x ⟨r, hr1⟩ = ar then w x else 0) := by
      intro ar; simp [hc]
    simp_rw [hcongr]
    rw [Finset.sum_ite_eq]
    simp
  · rw [Set.indicator_of_notMem hc]
    apply Finset.sum_eq_zero
    intro ar har
    have hnot : ¬(planePrefixProj p r hr (U x) = c ∧ U x ⟨r, hr1⟩ = ar) := fun h => hc h.1
    exact ite_eq_right hnot

/-- The total r-plane fiber mass of w under U summed over all prefixes b in planePrefixSet shifted
from the r-plane prefix of u. -/
noncomputable def planePrefixWeight :
    ∀ (p : ℕ), ∀ (r : ℕ), r ≤ (16 : ℕ) → ((Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ) →
      LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) → (Fin 16 → Set (Prod (ZMod p) (ZMod p))) →
      (∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)) →
      (Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ :=
  fun (p : ℕ) (r : ℕ) (hr : r ≤ (16 : ℕ)) (w : (Fin 16 → Prod (ZMod p) (ZMod p)) →
    ℝ) (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
    Prod (ZMod p) (ZMod p))) (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))) (f : ∀ (i₀ : Fin 16),
    (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)) (u : Fin 16 →
    Prod (ZMod p) (ZMod p)) => finsum (Set.indicator (planePrefixSet p r hr F f) (fun (b : Fin r →
    Prod (ZMod p) (ZMod p)) => planeFiberMass p r hr w U (planePrefixProj p r hr u - b)))

/-- If the 13-plane non-collinear triple mass of a weight w ∈ [0, C] (C ≥ 1) under U is at most 1,
then in every 13-plane prefix fiber H_c there exists an affine line outside which w ∘ U⁻¹ has total
mass at most C + 1. -/
theorem planeFiber13_exists_heavy_line :
    ∀ (p : ℕ), Nat.Prime p → ∀ (C : ℝ), (1 : ℝ) ≤ C → ∀ (w : (Fin 16 → Prod (ZMod p) (ZMod p)) →
      ℝ), (∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x ∧ w x ≤ C) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), planeNoncollinearTripleMass p (13 : ℕ) (Nat.le_add_right (13 : ℕ)
      (3 : ℕ)) w U ≤ (1 : ℝ) → ∀ (c : Fin 13 → Prod (ZMod p) (ZMod p)), ∃ (z₀ : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∃ (d : Fin 16 → Prod (ZMod p) (ZMod p)),
      planePrefixProj p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) z₀ = c ∧
      planePrefixProj p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) d = (0 : Fin 13 →
      Prod (ZMod p) (ZMod p)) ∧ d ≠ (0 : Fin 16 → Prod (ZMod p) (ZMod p)) ∧
      finsum (Set.indicator (Set.ofPred (fun (z : Fin 16 →
      Prod (ZMod p) (ZMod p)) => planePrefixProj p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) z = c ∧
      ∀ (s : ZMod p), z ≠ z₀ + SMul.smul s d)) (fun (z : Fin 16 →
      Prod (ZMod p) (ZMod p)) => w (LinearEquiv.symm U z))) ≤ C + (1 : ℝ) := by
  intro p hp C hC w hw U hT13 c
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr13 : (13 : ℕ) ≤ 16 := Nat.le_add_right 13 3
  let P := Prod (ZMod p) (ZMod p)
  let V := Fin 16 → P
  let Hc : Finset V := Finset.univ.filter (fun z => planePrefixProj p 13 hr13 z = c)
  let wU : V → ℝ := fun z => w (U.symm z)
  have hwU : ∀ z : V, 0 ≤ wU z ∧ wU z ≤ C := fun z => hw (U.symm z)
  let M : ℝ := Finset.sum Hc wU
  -- Construct a base point in Hc and a nonzero direction in the 13-plane kernel.
  let zBase : V := fun i => if h : i.val < 13 then c ⟨i.val, h⟩ else (0, 0)
  let dBase : V := fun i => if i = (13 : Fin 16) then ((1 : ZMod p), (0 : ZMod p)) else ((0 : ZMod p), (0 : ZMod p))
  have hzBase : planePrefixProj p 13 hr13 zBase = c := by
    funext t
    dsimp only [planePrefixProj, zBase]
    rw [dite_eq_left t.isLt]
  have hdBase0 : planePrefixProj p 13 hr13 dBase = 0 := by
    funext t
    dsimp only [planePrefixProj, dBase, Pi.zero_apply]
    have hne : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hr13⟩ : Fin 16) ≠ (13 : Fin 16) := by
      intro h
      have hv : t.val = 13 := congrArg Fin.val h
      omega
    rw [ite_eq_right hne]
    rfl
  have hdBase_nz : dBase ≠ 0 := by
    intro h0
    have h13 : dBase (13 : Fin 16) = (0, 0) := congrFun h0 (13 : Fin 16)
    dsimp only [dBase] at h13
    rw [ite_eq_left rfl] at h13
    have h10 : (1 : ZMod p) = (0 : ZMod p) := (Prod.mk.inj h13).1
    exact one_ne_zero h10
  by_cases hMle : M ≤ C + 1
  · use zBase, dBase
    exact ⟨hzBase, hdBase0, hdBase_nz, by
      rw [finsum_eq_sum_of_fintype]
      calc Finset.sum (Finset.univ : Finset V) (Set.indicator (Set.ofPred (fun z => planePrefixProj p 13 hr13 z = c ∧ ∀ (s : ZMod p), z ≠ zBase + SMul.smul s dBase)) wU)
          ≤ Finset.sum (Finset.univ : Finset V) (Set.indicator (Set.ofPred (fun z => planePrefixProj p 13 hr13 z = c)) wU) := by
            apply Finset.sum_le_sum
            intro z hz
            by_cases h1 : planePrefixProj p 13 hr13 z = c ∧ ∀ (s : ZMod p), z ≠ zBase + SMul.smul s dBase
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1.1]
            · rw [Set.indicator_of_notMem h1]
              by_cases h2 : planePrefixProj p 13 hr13 z = c
              · rw [Set.indicator_of_mem h2]; exact (hwU z).1
              · rw [Set.indicator_of_notMem h2]
        _ = M := by
            rw [← Finset.sum_subset (Finset.subset_univ Hc)]
            · apply Finset.sum_congr rfl
              intro z hz
              simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact Set.indicator_of_mem hz wU
            · intro z hz hnot
              simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact Set.indicator_of_notMem hnot wU
        _ ≤ C + 1 := hMle⟩
  · push Not at hMle
    -- Choose a pair (z₁, z₂) of distinct points in Hc minimizing off-line weight R.
    let Pne : Finset (Prod V V) := (Hc ×ˢ Hc).filter (fun q => q.1 ≠ q.2)
    have hPne : Pne.Nonempty := by
      use (zBase, zBase + dBase)
      simp only [Pne, Hc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      have hsum_proj : planePrefixProj p 13 hr13 (zBase + dBase) = c := by
        funext t
        have h1 := congrFun hzBase t
        have h2 := congrFun hdBase0 t
        change planePrefixProj p 13 hr13 zBase t + planePrefixProj p 13 hr13 dBase t = c t
        rw [h1, h2]
        exact add_zero (c t)
      have hne_pair : zBase ≠ zBase + dBase := by
        intro heq
        have h0 : dBase = 0 := by
          have h1 : zBase + dBase = zBase + 0 := by rw [add_zero]; exact heq.symm
          exact add_left_cancel h1
        exact hdBase_nz h0
      exact ⟨⟨hzBase, hsum_proj⟩, hne_pair⟩
    let R : Prod V V → ℝ := fun q =>
      Finset.sum (Hc.filter (fun z => ∀ (s : ZMod p), z ≠ q.1 + SMul.smul s (q.2 - q.1))) wU
    obtain ⟨qstar, hqstar_mem, hqstar_min⟩ := Finset.exists_min_image Pne R hPne
    simp only [Pne, Hc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hqstar_mem
    let z₀ : V := qstar.1
    let d : V := qstar.2 - qstar.1
    have hz₀ : planePrefixProj p 13 hr13 z₀ = c := hqstar_mem.1.1
    have hd0 : planePrefixProj p 13 hr13 d = 0 := by
      funext t
      have h1 := congrFun hqstar_mem.1.2 t
      have h2 := congrFun hqstar_mem.1.1 t
      change planePrefixProj p 13 hr13 qstar.2 t - planePrefixProj p 13 hr13 qstar.1 t = (0, 0)
      rw [h1, h2, sub_self]
      rfl
    have hdnz : d ≠ 0 := sub_ne_zero.mpr hqstar_mem.2.symm
    -- Lower bound planeNoncollinearTripleMass by R qstar * M * (M - C).
    have hT_ge : R qstar * (M * (M - C)) ≤ planeNoncollinearTripleMass p 13 hr13 w U := by
      let term3 : V → V → V → ℝ := fun z₁ z₂ z₃ =>
        if z₂ ≠ z₁ ∧ (∀ (s : ZMod p), z₃ ≠ z₁ + SMul.smul s (z₂ - z₁)) ∧
           planePrefixProj p 13 hr13 z₂ = planePrefixProj p 13 hr13 z₁ ∧
           planePrefixProj p 13 hr13 z₃ = planePrefixProj p 13 hr13 z₁
        then wU z₁ * wU z₂ * wU z₃ else 0
      have hunfold : planeNoncollinearTripleMass p 13 hr13 w U =
          Finset.sum (Finset.univ : Finset V) (fun z₁ => Finset.sum (Finset.univ : Finset V) (fun z₂ =>
            Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃))) := by
        unfold planeNoncollinearTripleMass
        rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp U.symm.toEquiv]
        apply Finset.sum_congr rfl; intro z₁ hz₁
        rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp U.symm.toEquiv]
        apply Finset.sum_congr rfl; intro z₂ hz₂
        rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp U.symm.toEquiv]
        apply Finset.sum_congr rfl; intro z₃ hz₃
        have hiff : (U.symm z₂ ≠ U.symm z₁ ∧ (∀ (s : ZMod p), U.symm z₃ ≠ U.symm z₁ + SMul.smul s (U.symm z₂ - U.symm z₁)) ∧
              planePrefixProj p 13 hr13 (U (U.symm z₂)) = planePrefixProj p 13 hr13 (U (U.symm z₁)) ∧
              planePrefixProj p 13 hr13 (U (U.symm z₃)) = planePrefixProj p 13 hr13 (U (U.symm z₁))) ↔
            (z₂ ≠ z₁ ∧ (∀ (s : ZMod p), z₃ ≠ z₁ + SMul.smul s (z₂ - z₁)) ∧
              planePrefixProj p 13 hr13 z₂ = planePrefixProj p 13 hr13 z₁ ∧
              planePrefixProj p 13 hr13 z₃ = planePrefixProj p 13 hr13 z₁) := by
          have happly : ∀ z : V, U (U.symm z) = z := fun z => LinearEquiv.apply_symm_apply U z
          simp_rw [happly]
          have hlin : ∀ (s : ZMod p), U.symm z₁ + SMul.smul s (U.symm z₂ - U.symm z₁) = U.symm (z₁ + SMul.smul s (z₂ - z₁)) := by
            intro s
            change U.symm z₁ + s • (U.symm z₂ - U.symm z₁) = U.symm (z₁ + s • (z₂ - z₁))
            rw [map_add, map_smul, map_sub]
          simp_rw [hlin]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨fun heq => h1 (congrArg U.symm heq), fun s hs => h2 s (congrArg U.symm hs), h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨fun heq => h1 (U.symm.injective heq), fun s hs => h2 s (U.symm.injective hs), h3, h4⟩
        dsimp only [term3]
        by_cases hc : z₂ ≠ z₁ ∧ (∀ (s : ZMod p), z₃ ≠ z₁ + SMul.smul s (z₂ - z₁)) ∧
            planePrefixProj p 13 hr13 z₂ = planePrefixProj p 13 hr13 z₁ ∧
            planePrefixProj p 13 hr13 z₃ = planePrefixProj p 13 hr13 z₁
        · rw [Set.indicator_of_mem (hiff.mpr hc), ite_eq_left hc]; rfl
        · rw [Set.indicator_of_notMem (mt hiff.mp hc), ite_eq_right hc]
      rw [hunfold]
      have hterm_nn : ∀ z₁ z₂ z₃ : V, 0 ≤ term3 z₁ z₂ z₃ := by
        intro z₁ z₂ z₃
        dsimp only [term3]
        by_cases h : z₂ ≠ z₁ ∧ (∀ (s : ZMod p), z₃ ≠ z₁ + SMul.smul s (z₂ - z₁)) ∧
            planePrefixProj p 13 hr13 z₂ = planePrefixProj p 13 hr13 z₁ ∧
            planePrefixProj p 13 hr13 z₃ = planePrefixProj p 13 hr13 z₁
        · rw [ite_eq_left h]; exact mul_nonneg (mul_nonneg (hwU z₁).1 (hwU z₂).1) (hwU z₃).1
        · rw [ite_eq_right h]
      have hsub1 : Finset.sum Hc (fun z₁ => Finset.sum (Hc.erase z₁) (fun z₂ => wU z₁ * wU z₂ * R (z₁, z₂))) ≤
          Finset.sum (Finset.univ : Finset V) (fun z₁ => Finset.sum (Finset.univ : Finset V) (fun z₂ =>
            Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃))) := by
        have houter : Finset.sum Hc (fun z₁ => Finset.sum (Finset.univ : Finset V) (fun z₂ => Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃))) ≤
            Finset.sum (Finset.univ : Finset V) (fun z₁ => Finset.sum (Finset.univ : Finset V) (fun z₂ => Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Hc)
            (fun z₁ hz₁ hnot => Finset.sum_nonneg (fun z₂ hz₂ => Finset.sum_nonneg (fun z₃ hz₃ => hterm_nn z₁ z₂ z₃)))
        apply le_trans (b := Finset.sum Hc (fun z₁ => Finset.sum (Finset.univ : Finset V) (fun z₂ => Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃))))
        · apply Finset.sum_le_sum
          intro z₁ hz₁
          have hmid : Finset.sum (Hc.erase z₁) (fun z₂ => Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃)) ≤
              Finset.sum (Finset.univ : Finset V) (fun z₂ => Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Hc.erase z₁))
              (fun z₂ hz₂ hnot => Finset.sum_nonneg (fun z₃ hz₃ => hterm_nn z₁ z₂ z₃))
          apply le_trans (b := Finset.sum (Hc.erase z₁) (fun z₂ => Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃)))
          · apply Finset.sum_le_sum
            intro z₂ hz₂
            let S3 : Finset V := Hc.filter (fun z => ∀ (s : ZMod p), z ≠ z₁ + SMul.smul s (z₂ - z₁))
            have hinn : Finset.sum S3 (fun z₃ => term3 z₁ z₂ z₃) ≤
                Finset.sum (Finset.univ : Finset V) (fun z₃ => term3 z₁ z₂ z₃) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S3) (fun z₃ hz₃ hnot => hterm_nn z₁ z₂ z₃)
            dsimp only [R]
            rw [Finset.mul_sum]
            apply le_trans (b := Finset.sum S3 (fun z₃ => term3 z₁ z₂ z₃))
            · apply Finset.sum_le_sum
              intro z₃ hz₃
              simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁
              simp only [Finset.mem_erase, Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hz₂
              simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hz₃
              have hcond : z₂ ≠ z₁ ∧ (∀ (s : ZMod p), z₃ ≠ z₁ + SMul.smul s (z₂ - z₁)) ∧
                  planePrefixProj p 13 hr13 z₂ = planePrefixProj p 13 hr13 z₁ ∧
                  planePrefixProj p 13 hr13 z₃ = planePrefixProj p 13 hr13 z₁ :=
                ⟨hz₂.1, hz₃.2, hz₂.2.trans hz₁.symm, hz₃.1.trans hz₁.symm⟩
              dsimp only [term3]
              rw [ite_eq_left hcond]
            · exact hinn
          · exact hmid
        · exact houter
      have hsub2 : R qstar * (M * (M - C)) ≤ Finset.sum Hc (fun z₁ => Finset.sum (Hc.erase z₁) (fun z₂ => wU z₁ * wU z₂ * R (z₁, z₂))) := by
        have hR_nn : 0 ≤ R qstar := Finset.sum_nonneg (fun z hz => (hwU z).1)
        have hMC_ge : M * (M - C) ≤ Finset.sum Hc (fun z₁ => wU z₁ * Finset.sum (Hc.erase z₁) wU) := by
          calc M * (M - C) = Finset.sum Hc (fun z₁ => wU z₁ * (M - C)) := by rw [← Finset.sum_mul]
            _ ≤ Finset.sum Hc (fun z₁ => wU z₁ * Finset.sum (Hc.erase z₁) wU) := by
                apply Finset.sum_le_sum
                intro z₁ hz₁
                have hdiff : M - C ≤ Finset.sum (Hc.erase z₁) wU := by
                  have herase := Finset.add_sum_erase Hc wU hz₁
                  have hleC := (hwU z₁).2
                  linarith
                exact mul_le_mul_of_nonneg_left hdiff (hwU z₁).1
        calc R qstar * (M * (M - C))
            ≤ R qstar * Finset.sum Hc (fun z₁ => wU z₁ * Finset.sum (Hc.erase z₁) wU) :=
              mul_le_mul_of_nonneg_left hMC_ge hR_nn
          _ = Finset.sum Hc (fun z₁ => Finset.sum (Hc.erase z₁) (fun z₂ => wU z₁ * wU z₂ * R qstar)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z₁ hz₁
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z₂ hz₂
              ring
          _ ≤ Finset.sum Hc (fun z₁ => Finset.sum (Hc.erase z₁) (fun z₂ => wU z₁ * wU z₂ * R (z₁, z₂))) := by
              apply Finset.sum_le_sum
              intro z₁ hz₁
              apply Finset.sum_le_sum
              intro z₂ hz₂
              have hmin : R qstar ≤ R (z₁, z₂) := by
                apply hqstar_min
                simp only [Pne, Finset.mem_filter, Finset.mem_product]
                simp only [Finset.mem_erase] at hz₂
                exact ⟨⟨hz₁, hz₂.2⟩, hz₂.1.symm⟩
              exact mul_le_mul_of_nonneg_left hmin (mul_nonneg (hwU z₁).1 (hwU z₂).1)
      exact le_trans hsub2 hsub1
    have hR_le : R qstar ≤ C + 1 := by
      have hR_nn : 0 ≤ R qstar := Finset.sum_nonneg (fun z hz => (hwU z).1)
      have hMM : (1 : ℝ) ≤ M * (M - C) := by nlinarith
      nlinarith
    use z₀, d
    exact ⟨hz₀, hd0, hdnz, by
      rw [finsum_eq_sum_of_fintype]
      have heq_R : Finset.sum (Finset.univ : Finset V) (Set.indicator (Set.ofPred (fun z => planePrefixProj p 13 hr13 z = c ∧ ∀ (s : ZMod p), z ≠ z₀ + SMul.smul s d)) wU) = R qstar := by
        dsimp only [R, z₀, d]
        rw [← Finset.sum_subset (Finset.subset_univ (Hc.filter (fun z => ∀ (s : ZMod p), z ≠ qstar.1 + SMul.smul s (qstar.2 - qstar.1))))]
        · apply Finset.sum_congr rfl
          intro z hz
          simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact Set.indicator_of_mem hz wU
        · intro z hz hnot
          simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact Set.indicator_of_notMem hnot wU
      rw [heq_R]
      exact hR_le⟩

/-- For a prime p, r ≤ 16, and a weight w ∈ [0, C], if B > 0 satisfies 2 C p ≤ B and 4 *
planeNoncollinearTripleMass ≤ B^3, then every r-plane fiber mass is at most B. -/
theorem planeFiberMass_le_of_tripleMass :
    ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℕ), ∀ (hr : r ≤ (16 : ℕ)), ∀ (C : ℝ), (0 : ℝ) ≤ C → ∀ (w : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x ∧ w x ≤ C) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), ∀ (B : ℝ), (0 : ℝ) < B → (2 : ℝ) * C * (p : ℝ) ≤ B →
      (4 : ℝ) * planeNoncollinearTripleMass p r hr w U ≤ B ^ (3 : ℕ) → ∀ (a : Fin r →
      Prod (ZMod p) (ZMod p)), planeFiberMass p r hr w U a ≤ B := by
  intro p hp r hr C hC w hw U B hB h2Cp h4T a
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let V := Fin 16 → Prod (ZMod p) (ZMod p)
  let Fa : Finset V := Finset.univ.filter (fun x => planePrefixProj p r hr (U x) = a)
  let M : ℝ := Finset.sum Fa w
  have hM_eq : planeFiberMass p r hr w U a = M := by
    unfold planeFiberMass
    rw [finsum_eq_sum_of_fintype]
    rw [← Finset.sum_subset (Finset.subset_univ Fa)]
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Set.indicator_of_mem hx w
    · intro x hx hnot
      simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact Set.indicator_of_notMem hnot w
  rw [hM_eq]
  by_contra hgt
  push Not at hgt
  have hMpos : 0 < M := lt_trans hB hgt
  have h2Cp_lt : 2 * C * (p : ℝ) < M := lt_of_le_of_lt h2Cp hgt
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  -- Lower bound the non-collinear triple mass on Fa by M^3 / 4.
  have hT_ge : M ^ 3 / 4 ≤ planeNoncollinearTripleMass p r hr w U := by
    let indT : V → V → V → ℝ := fun x y z =>
      Set.indicator (Set.ofPred (fun z' => y ≠ x ∧ (∀ (t : ZMod p), z' ≠ x + SMul.smul t (y - x)) ∧
        planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) ∧
        planePrefixProj p r hr (U z') = planePrefixProj p r hr (U x))) (fun z' => w x * w y * w z') z
    have hunfold : planeNoncollinearTripleMass p r hr w U =
        Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
          Finset.sum (Finset.univ : Finset V) (fun z => indT x y z))) := by
      unfold planeNoncollinearTripleMass
      rw [finsum_eq_sum_of_fintype]
      apply Finset.sum_congr rfl; intro x hx
      rw [finsum_eq_sum_of_fintype]
      apply Finset.sum_congr rfl; intro y hy
      rw [finsum_eq_sum_of_fintype]
    rw [hunfold]
    have hind_nn : ∀ x y z : V, 0 ≤ indT x y z := by
      intro x y z
      dsimp only [indT]
      by_cases h : y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
          planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) ∧
          planePrefixProj p r hr (U z) = planePrefixProj p r hr (U x)
      · rw [Set.indicator_of_mem h]
        exact mul_nonneg (mul_nonneg (hw x).1 (hw y).1) (hw z).1
      · rw [Set.indicator_of_notMem h]
    have hstep1 : Finset.sum Fa (fun x => Finset.sum (Fa.erase x) (fun y =>
        Finset.sum (Fa \ Finset.univ.image (fun (t : ZMod p) => x + SMul.smul t (y - x))) (fun z => w x * w y * w z))) ≤
        Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y =>
          Finset.sum (Finset.univ : Finset V) (fun z => indT x y z))) := by
      have houter : Finset.sum Fa (fun x => Finset.sum (Finset.univ : Finset V) (fun y => Finset.sum (Finset.univ : Finset V) (fun z => indT x y z))) ≤
          Finset.sum (Finset.univ : Finset V) (fun x => Finset.sum (Finset.univ : Finset V) (fun y => Finset.sum (Finset.univ : Finset V) (fun z => indT x y z))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fa)
          (fun x hx hnot => Finset.sum_nonneg (fun y hy => Finset.sum_nonneg (fun z hz => hind_nn x y z)))
      apply le_trans (b := Finset.sum Fa (fun x => Finset.sum (Finset.univ : Finset V) (fun y => Finset.sum (Finset.univ : Finset V) (fun z => indT x y z))))
      · apply Finset.sum_le_sum
        intro x hx
        have hmid : Finset.sum (Fa.erase x) (fun y => Finset.sum (Finset.univ : Finset V) (fun z => indT x y z)) ≤
            Finset.sum (Finset.univ : Finset V) (fun y => Finset.sum (Finset.univ : Finset V) (fun z => indT x y z)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Fa.erase x))
            (fun y hy hnot => Finset.sum_nonneg (fun z hz => hind_nn x y z))
        apply le_trans (b := Finset.sum (Fa.erase x) (fun y => Finset.sum (Finset.univ : Finset V) (fun z => indT x y z)))
        · apply Finset.sum_le_sum
          intro y hy
          let Lxy : Finset V := Finset.univ.image (fun (t : ZMod p) => x + SMul.smul t (y - x))
          have hinn : Finset.sum (Fa \ Lxy) (fun z => indT x y z) ≤
              Finset.sum (Finset.univ : Finset V) (fun z => indT x y z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Fa \ Lxy))
              (fun z hz hnot => hind_nn x y z)
          apply le_trans (b := Finset.sum (Fa \ Lxy) (fun z => indT x y z))
          · apply Finset.sum_le_sum
            intro z hz
            simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_erase, Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            simp only [Finset.mem_sdiff, Fa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hz
            have hcond : y ≠ x ∧ (∀ (t : ZMod p), z ≠ x + SMul.smul t (y - x)) ∧
                planePrefixProj p r hr (U y) = planePrefixProj p r hr (U x) ∧
                planePrefixProj p r hr (U z) = planePrefixProj p r hr (U x) := by
              exact ⟨hy.1, fun t ht => hz.2 ⟨t, ht.symm⟩, hy.2.trans hx.symm, hz.1.trans hx.symm⟩
            dsimp only [indT]
            rw [Set.indicator_of_mem hcond]
          · exact hinn
        · exact hmid
      · exact houter
    have hstep2 : M ^ 3 / 4 ≤ Finset.sum Fa (fun x => Finset.sum (Fa.erase x) (fun y =>
        Finset.sum (Fa \ Finset.univ.image (fun (t : ZMod p) => x + SMul.smul t (y - x))) (fun z => w x * w y * w z))) := by
      have hinner_ge : ∀ x ∈ Fa, ∀ y ∈ Fa.erase x,
          w x * w y * (M / 2) ≤ Finset.sum (Fa \ Finset.univ.image (fun (t : ZMod p) => x + SMul.smul t (y - x))) (fun z => w x * w y * w z) := by
        intro x hx y hy
        rw [← Finset.mul_sum]
        let Lxy : Finset V := Finset.univ.image (fun (t : ZMod p) => x + SMul.smul t (y - x))
        have hline_sum : Finset.sum (Fa ∩ Lxy) w ≤ C * (p : ℝ) := by
          calc Finset.sum (Fa ∩ Lxy) w
              ≤ Finset.sum Lxy w := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun z hz hnot => (hw z).1)
            _ ≤ Finset.sum Lxy (fun z => C) := Finset.sum_le_sum (fun z hz => (hw z).2)
            _ = (Lxy.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (p : ℝ) * C := by
                have hcard : Lxy.card ≤ p := by
                  calc Lxy.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
                    _ = p := by simp [ZMod.card]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
            _ = C * (p : ℝ) := by ring
        have hpart : Finset.sum (Fa \ Lxy) w + Finset.sum (Fa ∩ Lxy) w = M := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Fa Lxy), Finset.sdiff_union_inter]
        have hoff_ge : M / 2 ≤ Finset.sum (Fa \ Lxy) w := by linarith
        exact mul_le_mul_of_nonneg_left hoff_ge (mul_nonneg (hw x).1 (hw y).1)
      have hmid_ge : ∀ x ∈ Fa, w x * (M / 2) * (M / 2) ≤ Finset.sum (Fa.erase x) (fun y => w x * w y * (M / 2)) := by
        intro x hx
        have hfact : Finset.sum (Fa.erase x) (fun y => w x * w y * (M / 2)) = (w x * (M / 2)) * Finset.sum (Fa.erase x) w := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy; ring
        rw [hfact]
        have herase : Finset.sum (Fa.erase x) w = M - w x := by
          have h1 := Finset.add_sum_erase Fa w hx
          linarith
        rw [herase]
        have hMC : M / 2 ≤ M - w x := by
          have hwx := (hw x).2
          nlinarith
        have hnn : 0 ≤ w x * (M / 2) := mul_nonneg (hw x).1 (by linarith)
        nlinarith
      calc M ^ 3 / 4 = M * (M / 2) * (M / 2) := by ring
        _ = Finset.sum Fa (fun x => w x * (M / 2) * (M / 2)) := by
            simp_rw [← Finset.sum_mul]; rfl
        _ ≤ Finset.sum Fa (fun x => Finset.sum (Fa.erase x) (fun y => w x * w y * (M / 2))) :=
            Finset.sum_le_sum hmid_ge
        _ ≤ Finset.sum Fa (fun x => Finset.sum (Fa.erase x) (fun y =>
              Finset.sum (Fa \ Finset.univ.image (fun (t : ZMod p) => x + SMul.smul t (y - x))) (fun z => w x * w y * w z))) :=
            Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (hinner_ge x hx))
    exact le_trans hstep2 hstep1
  have hM3_le : M ^ 3 ≤ B ^ 3 := by linarith
  have hB3_lt : B ^ 3 < M ^ 3 := pow_lt_pow_left₀ hgt (le_of_lt hB) (by norm_num)
  linarith

/-- Summing planeThreeBoxMass over all shift triples (t₁₃, t₁₄, t₁₅) ∈ ((ZMod p)²)³ equals |F₁₃| *
|F₁₄| * |F₁₅| times the 13-plane fiber mass at σ₁₃(u) - a. -/
theorem planeThreeBoxMass_shift_sum :
    ∀ (p : ℕ), Nat.Prime p → ∀ (w : (Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ),
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), ∀ (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))), ∀ (u : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (a : Fin 13 → Prod (ZMod p) (ZMod p)),
      finsum (fun (t : Prod (Prod (ZMod p) (ZMod p)) (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p)))) => planeThreeBoxMass p w U F u a (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd
      (Prod.snd t))) = (Set.ncard (F (13 : Fin 16)) : ℝ) * (Set.ncard (F (14 : Fin 16)) : ℝ) *
      (Set.ncard (F (15 : Fin 16)) : ℝ) * planeFiberMass p (13 : ℕ) (Nat.le_add_right (13 : ℕ)
      (3 : ℕ)) w U (planePrefixProj p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ)) u - a) := by
  intro p hp w U F u a
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr13 : (13 : ℕ) ≤ 16 := Nat.le_add_right 13 3
  let P := Prod (ZMod p) (ZMod p)
  let P3 := Prod P (Prod P P)
  let V := Fin 16 → P
  let F13 : Finset P := Finset.univ.filter (fun q => q ∈ F (13 : Fin 16))
  let F14 : Finset P := Finset.univ.filter (fun q => q ∈ F (14 : Fin 16))
  let F15 : Finset P := Finset.univ.filter (fun q => q ∈ F (15 : Fin 16))
  have hnc_F : ∀ (i : Fin 16), (Finset.univ.filter (fun (q : P) => q ∈ F i)).card = Set.ncard (F i) := by
    intro i
    rw [← Set.ncard_coe_finset]
    congr 1; ext q; simp
  rw [finsum_eq_sum_of_fintype]
  have hunfold : ∀ t : P3, planeThreeBoxMass p w U F u a t.1 t.2.1 t.2.2 =
      Finset.sum (Finset.univ : Finset V) (fun z =>
        if planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
           u (13 : Fin 16) - z (13 : Fin 16) - t.1 ∈ F (13 : Fin 16) ∧
           u (14 : Fin 16) - z (14 : Fin 16) - t.2.1 ∈ F (14 : Fin 16) ∧
           u (15 : Fin 16) - z (15 : Fin 16) - t.2.2 ∈ F (15 : Fin 16)
        then w (U.symm z) else 0) := by
    intro t
    unfold planeThreeBoxMass
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl; intro z hz
    by_cases h : planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
        u (13 : Fin 16) - z (13 : Fin 16) - t.1 ∈ F (13 : Fin 16) ∧
        u (14 : Fin 16) - z (14 : Fin 16) - t.2.1 ∈ F (14 : Fin 16) ∧
        u (15 : Fin 16) - z (15 : Fin 16) - t.2.2 ∈ F (15 : Fin 16)
    · rw [Set.indicator_of_mem h, ite_eq_left h]
    · rw [Set.indicator_of_notMem h, ite_eq_right h]
  simp_rw [hunfold]
  rw [Finset.sum_comm]
  -- For each fixed z in the fiber, translating by u - z bijects the valid shifts with F13 × F14 × F15.
  have hcount_t : ∀ z : V,
      Finset.sum (Finset.univ : Finset P3) (fun t =>
        if planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
           u (13 : Fin 16) - z (13 : Fin 16) - t.1 ∈ F (13 : Fin 16) ∧
           u (14 : Fin 16) - z (14 : Fin 16) - t.2.1 ∈ F (14 : Fin 16) ∧
           u (15 : Fin 16) - z (15 : Fin 16) - t.2.2 ∈ F (15 : Fin 16)
        then w (U.symm z) else 0) =
      ((F13.card : ℝ) * (F14.card : ℝ) * (F15.card : ℝ)) *
        (if planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a then w (U.symm z) else 0) := by
    intro z
    by_cases hz : planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a
    · rw [ite_eq_left hz]
      let eShift : P3 ≃ P3 :=
        { toFun := fun t => (u (13 : Fin 16) - z (13 : Fin 16) - t.1, (u (14 : Fin 16) - z (14 : Fin 16) - t.2.1, u (15 : Fin 16) - z (15 : Fin 16) - t.2.2))
          invFun := fun q => (u (13 : Fin 16) - z (13 : Fin 16) - q.1, (u (14 : Fin 16) - z (14 : Fin 16) - q.2.1, u (15 : Fin 16) - z (15 : Fin 16) - q.2.2))
          left_inv := fun t => by
            apply Prod.ext
            · exact sub_sub_cancel (u (13 : Fin 16) - z (13 : Fin 16)) t.1
            · apply Prod.ext
              · exact sub_sub_cancel (u (14 : Fin 16) - z (14 : Fin 16)) t.2.1
              · exact sub_sub_cancel (u (15 : Fin 16) - z (15 : Fin 16)) t.2.2
          right_inv := fun q => by
            apply Prod.ext
            · exact sub_sub_cancel (u (13 : Fin 16) - z (13 : Fin 16)) q.1
            · apply Prod.ext
              · exact sub_sub_cancel (u (14 : Fin 16) - z (14 : Fin 16)) q.2.1
              · exact sub_sub_cancel (u (15 : Fin 16) - z (15 : Fin 16)) q.2.2 }
      have hrew : Finset.sum (Finset.univ : Finset P3) (fun t =>
          if planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
             u (13 : Fin 16) - z (13 : Fin 16) - t.1 ∈ F (13 : Fin 16) ∧
             u (14 : Fin 16) - z (14 : Fin 16) - t.2.1 ∈ F (14 : Fin 16) ∧
             u (15 : Fin 16) - z (15 : Fin 16) - t.2.2 ∈ F (15 : Fin 16)
          then w (U.symm z) else 0) =
          Finset.sum (Finset.univ : Finset P3) (fun q =>
            if q.1 ∈ F (13 : Fin 16) ∧ q.2.1 ∈ F (14 : Fin 16) ∧ q.2.2 ∈ F (15 : Fin 16) then w (U.symm z) else 0) := by
        rw [← Equiv.sum_comp eShift (fun q => if q.1 ∈ F (13 : Fin 16) ∧ q.2.1 ∈ F (14 : Fin 16) ∧ q.2.2 ∈ F (15 : Fin 16) then w (U.symm z) else 0)]
        apply Finset.sum_congr rfl; intro t ht
        simp [hz, eShift]
      rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ : Finset P3).filter (fun q => q.1 ∈ F (13 : Fin 16) ∧ q.2.1 ∈ F (14 : Fin 16) ∧ q.2.2 ∈ F (15 : Fin 16)) =
          F13 ×ˢ (F14 ×ˢ F15) := by
        ext q
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        simp only [Finset.mem_univ, true_and, F13, F14, F15, Finset.mem_filter]
      rw [hfilt, Finset.card_product, Finset.card_product]
      push_cast
      ring
    · rw [ite_eq_right hz, mul_zero]
      apply Finset.sum_eq_zero; intro t ht
      have hnot : ¬(planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
          u (13 : Fin 16) - z (13 : Fin 16) - t.1 ∈ F (13 : Fin 16) ∧
          u (14 : Fin 16) - z (14 : Fin 16) - t.2.1 ∈ F (14 : Fin 16) ∧
          u (15 : Fin 16) - z (15 : Fin 16) - t.2.2 ∈ F (15 : Fin 16)) := fun h => hz h.1
      exact ite_eq_right hnot
  rw [Finset.sum_congr rfl (fun z hz => hcount_t z)]
  rw [← Finset.mul_sum, hnc_F (13 : Fin 16), hnc_F (14 : Fin 16), hnc_F (15 : Fin 16)]
  congr 1
  symm
  unfold planeFiberMass
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp U.symm.toEquiv]
  apply Finset.sum_congr rfl; intro z hz
  have happ : U (U.symm z) = z := LinearEquiv.apply_symm_apply U z
  change Set.indicator (Set.ofPred (fun x => planePrefixProj p 13 hr13 (U x) = planePrefixProj p 13 hr13 u - a)) w (U.symm z) =
      (if planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a then w (U.symm z) else 0)
  by_cases h : planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a
  · rw [ite_eq_left h]
    have h' : planePrefixProj p 13 hr13 (U (U.symm z)) = planePrefixProj p 13 hr13 u - a := by rw [happ]; exact h
    exact Set.indicator_of_mem h' w
  · rw [ite_eq_right h]
    have h' : ¬(planePrefixProj p 13 hr13 (U (U.symm z)) = planePrefixProj p 13 hr13 u - a) := by rw [happ]; exact h
    exact Set.indicator_of_notMem h' w

/-- From the centered 5-plane fiber variance bound planeFiberVar ≤ 10 C^2 (log p)^6 p^16 and total
mass ≤ C p^16 (with C ≥ 1 and log p ≥ 1), every individual 5-plane fiber mass is at most 5 C (log
p)^3 p^8. -/
theorem planeFiber5_mass_le :
    ∀ (p : ℕ), Nat.Prime p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (1 : ℝ) ≤ Real.log (p : ℝ) → ∀ (w : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), finsum w ≤ C * ((p : ℝ) ^ (16 : ℕ)) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), planeFiberVar p (5 : ℕ) (Nat.le_add_right (5 : ℕ) (11 : ℕ)) w U ≤
      (10 : ℝ) * (C ^ (2 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^ (16 : ℕ)) → ∀ (a : Fin 5 →
      Prod (ZMod p) (ZMod p)), planeFiberMass p (5 : ℕ) (Nat.le_add_right (5 : ℕ) (11 : ℕ)) w U a ≤
      (5 : ℝ) * C * ((Real.log (p : ℝ)) ^ (3 : ℕ)) * ((p : ℝ) ^ (8 : ℕ)) := by
  intro p hp C hC hlog w hsumw U hvar a
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr5 : (5 : ℕ) ≤ 16 := Nat.le_add_right 5 11
  let A5 := Fin 5 → Prod (ZMod p) (ZMod p)
  let M : ℝ := finsum w
  let mu : A5 → ℝ := fun b => planeFiberMass p 5 hr5 w U b
  have hCpos : (0 : ℝ) < C := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hvar_sum : Finset.sum (Finset.univ : Finset A5) (fun b => (mu b - M / (p : ℝ) ^ 10) ^ 2) ≤
      10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by
    have heq : planeFiberVar p 5 hr5 w U = Finset.sum (Finset.univ : Finset A5) (fun b => (mu b - M / (p : ℝ) ^ 10) ^ 2) := by
      unfold planeFiberVar
      rw [finsum_eq_sum_of_fintype]
    rw [← heq]
    exact hvar
  have hsingle : (mu a - M / (p : ℝ) ^ 10) ^ 2 ≤ 10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by
    have h1 : (mu a - M / (p : ℝ) ^ 10) ^ 2 ≤
        Finset.sum (Finset.univ : Finset A5) (fun b => (mu b - M / (p : ℝ) ^ 10) ^ 2) :=
      Finset.single_le_sum (f := fun b => (mu b - M / (p : ℝ) ^ 10) ^ 2)
        (fun b hb => sq_nonneg (mu b - M / (p : ℝ) ^ 10)) (Finset.mem_univ a)
    exact le_trans h1 hvar_sum
  have hdiff_le : mu a - M / (p : ℝ) ^ 10 ≤ 4 * C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 := by
    have hsq : (mu a - M / (p : ℝ) ^ 10) ^ 2 ≤ (4 * C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8) ^ 2 := by
      calc (mu a - M / (p : ℝ) ^ 10) ^ 2
          ≤ 10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := hsingle
        _ ≤ 16 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by
            have hnn : 0 ≤ C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by positivity
            nlinarith
        _ = (4 * C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8) ^ 2 := by ring
    nlinarith [show (0 : ℝ) ≤ 4 * C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 by positivity]
  have hmean_le : M / (p : ℝ) ^ 10 ≤ C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 := by
    have h1 : M / (p : ℝ) ^ 10 ≤ C * (p : ℝ) ^ 6 := by
      rw [div_le_iff₀ (pow_pos hp_pos 10)]
      calc M ≤ C * (p : ℝ) ^ 16 := hsumw
        _ = C * (p : ℝ) ^ 6 * (p : ℝ) ^ 10 := by ring
    have hlog3 : (1 : ℝ) ≤ (Real.log (p : ℝ)) ^ 3 := one_le_pow₀ hlog
    have hp68 : (p : ℝ) ^ 6 ≤ (p : ℝ) ^ 8 := pow_le_pow_right₀ hp_ge1 (by norm_num)
    have h2 : C * (p : ℝ) ^ 6 ≤ C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 := by
      calc C * (p : ℝ) ^ 6 = C * 1 * (p : ℝ) ^ 6 := by ring
        _ ≤ C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 := by
            have hA : C * 1 ≤ C * (Real.log (p : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left hlog3 (le_of_lt hCpos)
            exact mul_le_mul hA hp68 (by positivity) (by positivity)
    exact le_trans h1 h2
  linarith

/-- From the centered 5-plane fiber variance bound planeFiberVar ≤ 10 C^2 (log p)^6 p^16, 10 (log
p)^6 ≤ p, and |F_i| ≤ C p, the zero-shifted 5-plane prefix weight is at most 2 C^6 p^11 for every
shift u. -/
theorem planePrefix5_weight_le :
    ∀ (p : ℕ), Nat.Prime p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (10 : ℝ) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) ≤
      (p : ℝ) → ∀ (w : (Fin 16 → Prod (ZMod p) (ZMod p)) → ℝ), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x) → finsum w ≤ C * ((p : ℝ) ^ (16 : ℕ)) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), planeFiberVar p (5 : ℕ) (Nat.le_add_right (5 : ℕ) (11 : ℕ)) w U ≤
      (10 : ℝ) * (C ^ (2 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^ (16 : ℕ)) → ∀ (F : Fin 16 →
      Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), (Set.ncard (F i) : ℝ) ≤ C * (p : ℝ)) →
      ∀ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), (∀ (i₀ : Fin 16), ∀ (b : Fin (Fin.val i₀) →
      Prod (ZMod p) (ZMod p)), f i₀ b = Prod.mk (0 : ZMod p) (0 : ZMod p)) → ∀ (u : Fin 16 →
      Prod (ZMod p) (ZMod p)), planePrefixWeight p (5 : ℕ) (Nat.le_add_right (5 : ℕ)
      (11 : ℕ)) w U F f u ≤ (2 : ℝ) * (C ^ (6 : ℕ)) * ((p : ℝ) ^ (11 : ℕ)) := by
  intro p hp C hC hlog6 w hw hsumw U hvar F hFcard f0 hf0 u
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr5 : (5 : ℕ) ≤ 16 := Nat.le_add_right 5 11
  let P := Prod (ZMod p) (ZMod p)
  let A5 := Fin 5 → P
  let M : ℝ := finsum w
  let mu : A5 → ℝ := fun a => planeFiberMass p 5 hr5 w U a
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hvar_sum : Finset.sum (Finset.univ : Finset A5) (fun a => (mu a - M / (p : ℝ) ^ 10) ^ 2) ≤
      10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by
    have heq : planeFiberVar p 5 hr5 w U = Finset.sum (Finset.univ : Finset A5) (fun a => (mu a - M / (p : ℝ) ^ 10) ^ 2) := by
      unfold planeFiberVar
      rw [finsum_eq_sum_of_fintype]
    rw [← heq]
    exact hvar
  let T5 : Finset A5 := Fintype.piFinset (fun (i : Fin 5) => Finset.univ.filter (fun (q : P) => q ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩))
  have hmem_T5 : ∀ (b : A5), b ∈ T5 ↔ b ∈ planePrefixSet p 5 hr5 F f0 := by
    intro b
    dsimp only [T5, planePrefixSet]
    rw [Fintype.mem_piFinset]
    constructor
    · intro hb i
      have hbi := hb i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbi
      have hsub : b i - f0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩ (fun t => b ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) = b i := by
        rw [hf0]
        exact sub_zero (b i)
      rw [hsub]
      exact hbi
    · intro hb i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hb i
      rw [hf0] at hi
      change b i - (0 : P) ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩ at hi
      rwa [sub_zero] at hi
  -- Bound |T5| = ∏_{i < 5} |F_i| ≤ C^5 p^5.
  have hT5_card : (T5.card : ℝ) ≤ C ^ 5 * (p : ℝ) ^ 5 := by
    have hcard : T5.card = Finset.prod (Finset.univ : Finset (Fin 5))
        (fun (i : Fin 5) => (Finset.univ.filter (fun (q : P) => q ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩)).card) :=
      Fintype.card_piFinset (fun (i : Fin 5) => Finset.univ.filter (fun (q : P) => q ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩))
    rw [hcard, Nat.cast_prod]
    let fc : Fin 5 → ℝ := fun i => ((Finset.univ.filter (fun (q : P) => q ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩)).card : ℝ)
    have hle_each : ∀ (i : Fin 5), fc i ≤ C * (p : ℝ) := by
      intro i
      dsimp only [fc]
      have hnc : (Finset.univ.filter (fun (q : P) => q ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩)).card =
          Set.ncard (F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩) := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext q
        simp
      rw [hnc]
      exact hFcard ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩
    have hnn_each : ∀ (i : Fin 5), (0 : ℝ) ≤ fc i := fun i => Nat.cast_nonneg ((Finset.univ.filter (fun (q : P) => q ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr5⟩)).card)
    have hCp_nn : (0 : ℝ) ≤ C * (p : ℝ) := by positivity
    have h01 : fc 0 * fc 1 ≤ (C * (p : ℝ)) * (C * (p : ℝ)) :=
      mul_le_mul (hle_each 0) (hle_each 1) (hnn_each 1) hCp_nn
    have h012 : fc 0 * fc 1 * fc 2 ≤ (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) :=
      mul_le_mul h01 (hle_each 2) (hnn_each 2) (by positivity)
    have h0123 : fc 0 * fc 1 * fc 2 * fc 3 ≤ (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) :=
      mul_le_mul h012 (hle_each 3) (hnn_each 3) (by positivity)
    have h01234 : fc 0 * fc 1 * fc 2 * fc 3 * fc 4 ≤ (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) :=
      mul_le_mul h0123 (hle_each 4) (hnn_each 4) (by positivity)
    have hprod_le : Finset.prod (Finset.univ : Finset (Fin 5)) fc ≤ C ^ 5 * (p : ℝ) ^ 5 := by
      rw [Fin.prod_univ_five]
      have hring : (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) * (C * (p : ℝ)) = C ^ 5 * (p : ℝ) ^ 5 := by ring
      linarith
    exact hprod_le
  have hW5_eq : planePrefixWeight p 5 hr5 w U F f0 u = Finset.sum T5 (fun b => mu (planePrefixProj p 5 hr5 u - b)) := by
    unfold planePrefixWeight
    rw [finsum_eq_sum_of_fintype]
    rw [← Finset.sum_subset (Finset.subset_univ T5)]
    · apply Finset.sum_congr rfl
      intro b hb
      exact Set.indicator_of_mem ((hmem_T5 b).mp hb) (fun b' => planeFiberMass p 5 hr5 w U (planePrefixProj p 5 hr5 u - b'))
    · intro b hb hnot
      exact Set.indicator_of_notMem (mt (hmem_T5 b).mpr hnot) (fun b' => planeFiberMass p 5 hr5 w U (planePrefixProj p 5 hr5 u - b'))
  rw [hW5_eq]
  -- Split into mean contribution plus centered deviation bounded by Cauchy-Schwarz.
  let d : A5 → ℝ := fun b => mu (planePrefixProj p 5 hr5 u - b) - M / (p : ℝ) ^ 10
  have hsplit : Finset.sum T5 (fun b => mu (planePrefixProj p 5 hr5 u - b)) =
      (T5.card : ℝ) * (M / (p : ℝ) ^ 10) + Finset.sum T5 d := by
    have hterm : ∀ b, mu (planePrefixProj p 5 hr5 u - b) = M / (p : ℝ) ^ 10 + d b := by
      intro b; dsimp only [d]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  have hmain : (T5.card : ℝ) * (M / (p : ℝ) ^ 10) ≤ C ^ 6 * (p : ℝ) ^ 11 := by
    have hM_nn : 0 ≤ M := by
      dsimp only [M]
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_nonneg (fun x hx => hw x)
    have hM_div : M / (p : ℝ) ^ 10 ≤ C * (p : ℝ) ^ 6 := by
      rw [div_le_iff₀ (pow_pos hp_pos 10)]
      calc M ≤ C * (p : ℝ) ^ 16 := hsumw
        _ = C * (p : ℝ) ^ 6 * (p : ℝ) ^ 10 := by ring
    calc (T5.card : ℝ) * (M / (p : ℝ) ^ 10)
        ≤ (C ^ 5 * (p : ℝ) ^ 5) * (C * (p : ℝ) ^ 6) :=
          mul_le_mul hT5_card hM_div (div_nonneg hM_nn (pow_nonneg (le_of_lt hp_pos) 10)) (by positivity)
      _ = C ^ 6 * (p : ℝ) ^ 11 := by ring
  have hcs_sum_sq : Finset.sum T5 (fun b => d b ^ 2) ≤ 10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16 := by
    let shift : A5 → A5 := fun b => planePrefixProj p 5 hr5 u - b
    have hinj : Function.Injective shift := by
      intro b₁ b₂ hb
      dsimp only [shift] at hb
      exact sub_right_inj.mp hb
    have hsub : Finset.sum T5 (fun b => d b ^ 2) =
        Finset.sum (T5.image shift) (fun a => (mu a - M / (p : ℝ) ^ 10) ^ 2) := by
      rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ h => hinj h)]
    rw [hsub]
    have hle_univ : Finset.sum (T5.image shift) (fun a => (mu a - M / (p : ℝ) ^ 10) ^ 2) ≤
        Finset.sum (Finset.univ : Finset A5) (fun a => (mu a - M / (p : ℝ) ^ 10) ^ 2) :=
      Finset.sum_le_univ_sum_of_nonneg (fun a => sq_nonneg (mu a - M / (p : ℝ) ^ 10))
    exact le_trans hle_univ hvar_sum
  have hrem : Finset.sum T5 d ≤ C ^ 6 * (p : ℝ) ^ 11 := by
    by_cases hpos : Finset.sum T5 d ≤ 0
    · linarith [show (0 : ℝ) ≤ C ^ 6 * (p : ℝ) ^ 11 by positivity]
    · push Not at hpos
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq T5 (fun b => (1 : ℝ)) d
      have h1sum : Finset.sum T5 (fun b => (1 : ℝ) ^ 2) = (T5.card : ℝ) := by simp
      have hmul1 : Finset.sum T5 (fun b => (1 : ℝ) * d b) = Finset.sum T5 d := by simp
      rw [h1sum, hmul1] at hcs
      have hsq_le : (Finset.sum T5 d) ^ 2 ≤ (C ^ 6 * (p : ℝ) ^ 11) ^ 2 := by
        have hC7 : C ^ 7 ≤ C ^ 12 := pow_le_pow_right₀ hC (by norm_num)
        calc (Finset.sum T5 d) ^ 2
            ≤ (T5.card : ℝ) * Finset.sum T5 (fun b => d b ^ 2) := hcs
          _ ≤ (C ^ 5 * (p : ℝ) ^ 5) * (10 * C ^ 2 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ 16) :=
              mul_le_mul hT5_card hcs_sum_sq (Finset.sum_nonneg (fun b hb => sq_nonneg (d b))) (by positivity)
          _ = C ^ 7 * (10 * (Real.log (p : ℝ)) ^ 6) * (p : ℝ) ^ 21 := by ring
          _ ≤ C ^ 12 * (p : ℝ) * (p : ℝ) ^ 21 := by
              have h1 : C ^ 7 * (10 * (Real.log (p : ℝ)) ^ 6) ≤ C ^ 12 * (p : ℝ) :=
                mul_le_mul hC7 hlog6 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (C ^ 6 * (p : ℝ) ^ 11) ^ 2 := by ring
      nlinarith [show (0 : ℝ) ≤ C ^ 6 * (p : ℝ) ^ 11 by positivity]
  linarith

/-- If the 13-plane non-collinear triple mass of w ∈ [0, C] (C ≥ 1) under U is at most 1 and each
F_i meets every affine line in (ZMod p)² in at most C points, then planeThreeBoxMass lies in [0, C^2
+ C + 1] for all shifts. -/
theorem planeThreeBoxMass_le :
    ∀ (p : ℕ), Nat.Prime p → ∀ (C : ℝ), (1 : ℝ) ≤ C → ∀ (w : (Fin 16 → Prod (ZMod p) (ZMod p)) →
      ℝ), (∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x ∧ w x ≤ C) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), planeNoncollinearTripleMass p (13 : ℕ) (Nat.le_add_right (13 : ℕ)
      (3 : ℕ)) w U ≤ (1 : ℝ) → ∀ (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16),
      ∀ (α : ZMod p), ∀ (β : ZMod p), ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p)) →
      (Set.ncard (Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => α * Prod.fst q + β * Prod.snd q = γ ∧
      q ∈ F i)) : ℝ) ≤ C) → ∀ (u : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (a : Fin 13 →
      Prod (ZMod p) (ZMod p)), ∀ (t₁₃ : Prod (ZMod p) (ZMod p)), ∀ (t₁₄ : Prod (ZMod p) (ZMod p)),
      ∀ (t₁₅ : Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ planeThreeBoxMass p w U F u a t₁₃ t₁₄ t₁₅ ∧
      planeThreeBoxMass p w U F u a t₁₃ t₁₄ t₁₅ ≤ C ^ (2 : ℕ) + C + (1 : ℝ) := by
  intro p hp C hC w hw U hT13 F hFline u a t₁₃ t₁₄ t₁₅
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr13 : (13 : ℕ) ≤ 16 := Nat.le_add_right 13 3
  let P := Prod (ZMod p) (ZMod p)
  let V := Fin 16 → P
  let wU : V → ℝ := fun z => w (U.symm z)
  have hwU : ∀ z : V, 0 ≤ wU z ∧ wU z ≤ C := fun z => hw (U.symm z)
  let c : Fin 13 → P := planePrefixProj p 13 hr13 u - a
  let Sbox : Finset V := Finset.univ.filter (fun z =>
    planePrefixProj p 13 hr13 z = c ∧
    u (13 : Fin 16) - z (13 : Fin 16) - t₁₃ ∈ F (13 : Fin 16) ∧
    u (14 : Fin 16) - z (14 : Fin 16) - t₁₄ ∈ F (14 : Fin 16) ∧
    u (15 : Fin 16) - z (15 : Fin 16) - t₁₅ ∈ F (15 : Fin 16))
  have hX_eq : planeThreeBoxMass p w U F u a t₁₃ t₁₄ t₁₅ = Finset.sum Sbox wU := by
    unfold planeThreeBoxMass
    rw [finsum_eq_sum_of_fintype]
    rw [← Finset.sum_subset (Finset.subset_univ Sbox)]
    · apply Finset.sum_congr rfl
      intro z hz
      simp only [Sbox, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact Set.indicator_of_mem hz wU
    · intro z hz hnot
      simp only [Sbox, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact Set.indicator_of_notMem hnot wU
  rw [hX_eq]
  constructor
  · exact Finset.sum_nonneg (fun z hz => (hwU z).1)
  · obtain ⟨z₀, d, hz₀, hd0, hdnz, hoff⟩ := planeFiber13_exists_heavy_line p hp C hC w hw U hT13 c
    let L : Finset V := Finset.univ.image (fun (s : ZMod p) => z₀ + SMul.smul s d)
    have hsplit : Finset.sum Sbox wU = Finset.sum (Sbox \ L) wU + Finset.sum (Sbox ∩ L) wU := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Sbox L), Finset.sdiff_union_inter]
    rw [hsplit]
    -- Bound the off-line contribution by C + 1.
    have hoff_le : Finset.sum (Sbox \ L) wU ≤ C + 1 := by
      let indOff : V → ℝ := Set.indicator (Set.ofPred (fun z => planePrefixProj p 13 hr13 z = c ∧ ∀ (s : ZMod p), z ≠ z₀ + SMul.smul s d)) wU
      have h1 : Finset.sum (Sbox \ L) wU ≤ Finset.sum (Finset.univ : Finset V) indOff := by
        have hsub : Finset.sum (Sbox \ L) indOff ≤ Finset.sum (Finset.univ : Finset V) indOff :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Sbox \ L)) (fun z hz hnot => by
            by_cases h : planePrefixProj p 13 hr13 z = c ∧ ∀ (s : ZMod p), z ≠ z₀ + SMul.smul s d
            · exact le_of_le_of_eq (hwU z).1 (Set.indicator_of_mem h wU).symm
            · exact le_of_eq (Set.indicator_of_notMem h wU).symm)
        apply le_trans (b := Finset.sum (Sbox \ L) indOff)
        · apply Finset.sum_le_sum
          intro z hz
          simp only [Finset.mem_sdiff, Sbox, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hz
          have hcond : planePrefixProj p 13 hr13 z = c ∧ ∀ (s : ZMod p), z ≠ z₀ + SMul.smul s d :=
            ⟨hz.1.1, fun s hs => hz.2 ⟨s, hs.symm⟩⟩
          exact le_of_eq (Set.indicator_of_mem hcond wU).symm
        · exact hsub
      rw [finsum_eq_sum_of_fintype] at hoff
      exact le_trans h1 hoff
    -- Bound the on-line contribution by C^2 using a nonzero coordinate of d in {13, 14, 15}.
    have hcoord_nz : ∃ (i : Fin 16), ∃ (ti : P), d i ≠ (0, 0) ∧ ∀ z ∈ Sbox, u i - z i - ti ∈ F i := by
      by_cases h13 : d (13 : Fin 16) ≠ (0, 0)
      · exact ⟨(13 : Fin 16), t₁₃, h13, fun z hz => by simp only [Sbox, Finset.mem_filter, Finset.mem_univ, true_and] at hz; exact hz.2.1⟩
      · by_cases h14 : d (14 : Fin 16) ≠ (0, 0)
        · exact ⟨(14 : Fin 16), t₁₄, h14, fun z hz => by simp only [Sbox, Finset.mem_filter, Finset.mem_univ, true_and] at hz; exact hz.2.2.1⟩
        · by_cases h15 : d (15 : Fin 16) ≠ (0, 0)
          · exact ⟨(15 : Fin 16), t₁₅, h15, fun z hz => by simp only [Sbox, Finset.mem_filter, Finset.mem_univ, true_and] at hz; exact hz.2.2.2⟩
          · push Not at h13 h14 h15
            exfalso
            apply hdnz
            funext k
            by_cases hk : k.val < 13
            · exact congrFun hd0 ⟨k.val, hk⟩
            · have hk_cases : k = (13 : Fin 16) ∨ k = (14 : Fin 16) ∨ k = (15 : Fin 16) := by
                have hlt := k.isLt
                have hv : k.val = 13 ∨ k.val = 14 ∨ k.val = 15 := by omega
                rcases hv with h | h | h
                · left; exact Fin.ext h
                · right; left; exact Fin.ext h
                · right; right; exact Fin.ext h
              rcases hk_cases with rfl | rfl | rfl
              · exact h13
              · exact h14
              · exact h15
    obtain ⟨iStar, tStar, hdi_nz, hbox_i⟩ := hcoord_nz
    let α : ZMod p := -(d iStar).2
    let β : ZMod p := (d iStar).1
    have hαβ : α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p) := by
      by_contra hboth
      push Not at hboth
      apply hdi_nz
      ext
      · exact hboth.2
      · exact neg_eq_zero.mp hboth.1
    let q₀ : P := u iStar - z₀ iStar - tStar
    let γ : ZMod p := α * q₀.1 + β * q₀.2
    let LineFi : Finset P := Finset.univ.filter (fun q => α * q.1 + β * q.2 = γ ∧ q ∈ F iStar)
    have hLineFi_card : (LineFi.card : ℝ) ≤ C := by
      have hnc : LineFi.card = Set.ncard (Set.ofPred (fun (q : P) => α * q.1 + β * q.2 = γ ∧ q ∈ F iStar)) := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext q
        simp only [LineFi, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hnc]
      exact hFline iStar α β γ hαβ
    let φ : V → P := fun z => u iStar - z iStar - tStar
    have hcard_inter : (Sbox ∩ L).card ≤ LineFi.card := by
      apply Finset.card_le_card_of_injOn φ
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_inter, L, Finset.mem_image, Finset.mem_univ, true_and] at hz
        obtain ⟨hz_box, s, rfl⟩ := hz
        simp only [Finset.mem_coe, LineFi, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · dsimp only [φ, α, β, γ, q₀]
          change -(d iStar).2 * ((u iStar).1 - ((z₀ iStar).1 + s * (d iStar).1) - tStar.1) +
                 (d iStar).1 * ((u iStar).2 - ((z₀ iStar).2 + s * (d iStar).2) - tStar.2) =
                 -(d iStar).2 * ((u iStar).1 - (z₀ iStar).1 - tStar.1) +
                 (d iStar).1 * ((u iStar).2 - (z₀ iStar).2 - tStar.2)
          ring
        · exact hbox_i (z₀ + SMul.smul s d) hz_box
      · intro z₁ hz₁ z₂ hz₂ hφ
        simp only [Finset.mem_coe, Finset.mem_inter, L, Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
        obtain ⟨hb₁, s₁, rfl⟩ := hz₁
        obtain ⟨hb₂, s₂, rfl⟩ := hz₂
        have hsub : (s₁ - s₂) • d iStar = 0 := by
          dsimp only [φ] at hφ
          have h1 : (z₀ + SMul.smul s₁ d) iStar = (z₀ + SMul.smul s₂ d) iStar := by
            have ha : u iStar - (z₀ + SMul.smul s₁ d) iStar = u iStar - (z₀ + SMul.smul s₂ d) iStar :=
              sub_left_inj.mp hφ
            exact sub_right_inj.mp ha
          have h2 : s₁ • d iStar = s₂ • d iStar := add_left_cancel h1
          rw [sub_smul, sub_eq_zero]
          exact h2
        have hs : s₁ = s₂ := by
          have hdi_nz' : d iStar ≠ 0 := hdi_nz
          have hzero : s₁ - s₂ = 0 := (smul_eq_zero.mp hsub).resolve_right hdi_nz'
          exact sub_eq_zero.mp hzero
        rw [hs]
    have hon_le : Finset.sum (Sbox ∩ L) wU ≤ C ^ 2 := by
      calc Finset.sum (Sbox ∩ L) wU
          ≤ Finset.sum (Sbox ∩ L) (fun z => C) := Finset.sum_le_sum (fun z hz => (hwU z).2)
        _ = ((Sbox ∩ L).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (LineFi.card : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inter) (by linarith)
        _ ≤ C * C := mul_le_mul_of_nonneg_right hLineFi_card (by linarith)
        _ = C ^ 2 := by ring
    linarith

/-- Under the variance bound at r = 5 and triple-mass bounds at r = 6, ..., 12, every r-plane fiber
mass (5 ≤ r ≤ 12) is uniformly bounded by the peeling step cap B_r* = (e^2 C A p^(15 - r)) / (35 log
p) whenever A ≥ 2 C^6. -/
theorem planeFiberMass_peel_uniform_bound :
    ∀ (p : ℕ), Nat.Prime p → (10 : ℕ) ≤ p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (1 : ℝ) ≤ Real.log (p : ℝ) →
      (10 : ℝ) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) ≤ (p : ℝ) →
      (625 : ℝ) * ((Real.log (p : ℝ)) ^ (9 : ℕ)) ≤ (p : ℝ) ^ (3 : ℕ) → ∀ (w : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ w x ∧ w x ≤ C) →
      finsum w ≤ C * ((p : ℝ) ^ (16 : ℕ)) → ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p))),
      planeFiberVar p (5 : ℕ) (Nat.le_add_right (5 : ℕ) (11 : ℕ)) w U ≤
      (10 : ℝ) * (C ^ (2 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^ (16 : ℕ)) →
      (∀ (s : ℕ), (6 : ℕ) ≤ s → s ≤ (12 : ℕ) → ∀ (hs : s ≤ (16 : ℕ)),
      planeNoncollinearTripleMass p s hs w U ≤ (10 : ℝ) * (C ^ (3 : ℕ)) * ((Real.log (p : ℝ)) ^
      (6 : ℕ)) * ((p : ℝ) ^ (48 - 4 * s))) → ∀ (r : ℕ), (5 : ℕ) ≤ r → r ≤ (12 : ℕ) →
      ∀ (hr : r ≤ (16 : ℕ)), ∀ (A : ℝ), (2 : ℝ) * (C ^ (6 : ℕ)) ≤ A → ∀ (a : Fin r →
      Prod (ZMod p) (ZMod p)), planeFiberMass p r hr w U a ≤
      (Real.exp (1 : ℝ) ^ (2 : ℕ) * (C * A * ((p : ℝ) ^ (15 - r)))) / ((35 : ℝ) * Real.log (p : ℝ)) :=
      by
  intro p hp hp10 C hC hlog hlog6 hlog9 w hw hsumw U hvar htrip r hr5 hr12 hr A hA a
  have hCpos : (0 : ℝ) < C := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge10 : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
  have hlog_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hA_pos : (0 : ℝ) < A := by
    have h1 : (0 : ℝ) < 2 * C ^ 6 := by positivity
    linarith
  have hexp2_gt7 : (7 : ℝ) < Real.exp (1 : ℝ) ^ 2 := by
    have he : (2.7 : ℝ) < Real.exp (1 : ℝ) := lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith
  let Bstar : ℝ := (Real.exp (1 : ℝ) ^ 2 * (C * A * (p : ℝ) ^ (15 - r))) / (35 * Real.log (p : ℝ))
  have hBstar_pos : (0 : ℝ) < Bstar := by positivity
  have hBstar_ge : (2 * C * (p : ℝ) ^ (15 - r)) / (5 * Real.log (p : ℝ)) ≤ Bstar := by
    dsimp only [Bstar]
    have hA_ge2 : (2 : ℝ) ≤ A := by
      have hC6 : (1 : ℝ) ≤ C ^ 6 := one_le_pow₀ hC
      linarith
    have hCA : (14 : ℝ) * C ≤ Real.exp (1 : ℝ) ^ 2 * C * A := by
      have h1 : (7 : ℝ) * C ≤ Real.exp (1 : ℝ) ^ 2 * C := by nlinarith
      nlinarith
    have hnum : 14 * C * (p : ℝ) ^ (15 - r) ≤ Real.exp (1 : ℝ) ^ 2 * (C * A * (p : ℝ) ^ (15 - r)) := by
      have hpnn : (0 : ℝ) ≤ (p : ℝ) ^ (15 - r) := by positivity
      calc 14 * C * (p : ℝ) ^ (15 - r)
          ≤ (Real.exp (1 : ℝ) ^ 2 * C * A) * (p : ℝ) ^ (15 - r) := mul_le_mul_of_nonneg_right hCA hpnn
        _ = Real.exp (1 : ℝ) ^ 2 * (C * A * (p : ℝ) ^ (15 - r)) := by ring
    have hrew : (2 * C * (p : ℝ) ^ (15 - r)) / (5 * Real.log (p : ℝ)) =
        (14 * C * (p : ℝ) ^ (15 - r)) / (35 * Real.log (p : ℝ)) := by
      field_simp [ne_of_gt hlog_pos]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  by_cases hr_eq5 : r = 5
  · subst hr_eq5
    have h5 := planeFiber5_mass_le p hp C hC hlog w hsumw U hvar a
    have hlog4 : 25 * (Real.log (p : ℝ)) ^ 4 ≤ 2 * (p : ℝ) ^ 2 := by
      have h1 : (Real.log (p : ℝ)) ^ 4 ≤ (Real.log (p : ℝ)) ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
      nlinarith
    have hle_B : 5 * C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 ≤ (2 * C * (p : ℝ) ^ (15 - 5)) / (5 * Real.log (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hp10eq : (p : ℝ) ^ (15 - 5) = (p : ℝ) ^ 8 * (p : ℝ) ^ 2 := by ring
      rw [hp10eq]
      have hstep : 5 * C * (Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ 8 * (5 * Real.log (p : ℝ)) =
          (25 * (Real.log (p : ℝ)) ^ 4) * (C * (p : ℝ) ^ 8) := by ring
      rw [hstep]
      have hnn : (0 : ℝ) ≤ C * (p : ℝ) ^ 8 := by positivity
      calc (25 * (Real.log (p : ℝ)) ^ 4) * (C * (p : ℝ) ^ 8)
          ≤ (2 * (p : ℝ) ^ 2) * (C * (p : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hlog4 hnn
        _ = 2 * C * ((p : ℝ) ^ 8 * (p : ℝ) ^ 2) := by ring
    exact le_trans h5 (le_trans hle_B hBstar_ge)
  · have hr6 : 6 ≤ r := by omega
    have h2Cp : 2 * C * (p : ℝ) ≤ Bstar := by
      have h5log : 5 * Real.log (p : ℝ) ≤ (p : ℝ) ^ 2 := by
        have h1 : Real.log (p : ℝ) ≤ (Real.log (p : ℝ)) ^ 6 := by
          calc Real.log (p : ℝ) = (Real.log (p : ℝ)) ^ 1 := (pow_one (Real.log (p : ℝ))).symm
            _ ≤ (Real.log (p : ℝ)) ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
        nlinarith
      have hp3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (15 - r) := pow_le_pow_right₀ (by linarith) (by omega)
      have hle1 : 2 * C * (p : ℝ) ≤ (2 * C * (p : ℝ) ^ (15 - r)) / (5 * Real.log (p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * C * (p : ℝ) * (5 * Real.log (p : ℝ))
            ≤ 2 * C * (p : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h5log (by positivity)
          _ = 2 * C * (p : ℝ) ^ 3 := by ring
          _ ≤ 2 * C * (p : ℝ) ^ (15 - r) := mul_le_mul_of_nonneg_left hp3 (by positivity)
      exact le_trans hle1 hBstar_ge
    have h4T : 4 * planeNoncollinearTripleMass p r hr w U ≤ Bstar ^ 3 := by
      have hTr := htrip r hr6 hr12 hr
      have hB3_ge : (8 * C ^ 3 * (p : ℝ) ^ (45 - 3 * r)) / (125 * (Real.log (p : ℝ)) ^ 3) ≤ Bstar ^ 3 := by
        have hpow : ((2 * C * (p : ℝ) ^ (15 - r)) / (5 * Real.log (p : ℝ))) ^ 3 =
            (8 * C ^ 3 * (p : ℝ) ^ (45 - 3 * r)) / (125 * (Real.log (p : ℝ)) ^ 3) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
          have hexp : (15 - r) * 3 = 45 - 3 * r := by omega
          rw [hexp]
          ring
        rw [← hpow]
        exact pow_le_pow_left₀ (by positivity) hBstar_ge 3
      have hcmp : 4 * (10 * C ^ 3 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ (48 - 4 * r)) ≤
          (8 * C ^ 3 * (p : ℝ) ^ (45 - 3 * r)) / (125 * (Real.log (p : ℝ)) ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have hexp_split : (p : ℝ) ^ (45 - 3 * r) = (p : ℝ) ^ (48 - 4 * r) * (p : ℝ) ^ (r - 3) := by
          rw [← pow_add]
          congr 1
          omega
        have hpr3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (r - 3) := pow_le_pow_right₀ (by linarith) (by omega)
        have hstep : 4 * (10 * C ^ 3 * (Real.log (p : ℝ)) ^ 6 * (p : ℝ) ^ (48 - 4 * r)) * (125 * (Real.log (p : ℝ)) ^ 3) =
            (8 * C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) * (625 * (Real.log (p : ℝ)) ^ 9) := by ring
        rw [hstep, hexp_split]
        calc (8 * C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) * (625 * (Real.log (p : ℝ)) ^ 9)
            ≤ (8 * C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hlog9 (by positivity)
          _ ≤ (8 * C ^ 3 * (p : ℝ) ^ (48 - 4 * r)) * (p : ℝ) ^ (r - 3) := mul_le_mul_of_nonneg_left hpr3 (by positivity)
          _ = 8 * C ^ 3 * ((p : ℝ) ^ (48 - 4 * r) * (p : ℝ) ^ (r - 3)) := by ring
      linarith
    exact planeFiberMass_le_of_tripleMass p hp r hr C (le_of_lt hCpos) w hw U Bstar hBstar_pos h2Cp h4T a

end Erdos66
