module

public import Erdos66.Projection.Mass

/-! # Choosing translations from previously read coordinates -/

@[expose] public section

namespace Erdos66

/-- For every real C ≥ 1, there exists a threshold p₀ ≥ 10 such that every natural number p ≥ p₀
satisfies log p ≥ 1, 10 (log p)^6 ≤ p, 625 (log p)^9 ≤ p^3, and 10 C^3 (log p)^6 < p^4. -/
theorem exists_prime_log_threshold :
    ∀ (C : ℝ), (1 : ℝ) ≤ C → ∃ (p₀ : ℕ), (10 : ℕ) ≤ p₀ ∧ ∀ (p : ℕ), p₀ ≤ p →
      (1 : ℝ) ≤ Real.log (p : ℝ) ∧ (10 : ℝ) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) ≤ (p : ℝ) ∧
      (625 : ℝ) * ((Real.log (p : ℝ)) ^ (9 : ℕ)) ≤ (p : ℝ) ^ (3 : ℕ) ∧
      (10 : ℝ) * (C ^ (3 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) < (p : ℝ) ^ (4 : ℕ) := by
  intro C hC
  let N1 : ℕ := 10 ^ 15
  let p₀ : ℕ := max N1 (Nat.ceil (10 * C ^ 3) + 1)
  use p₀
  constructor
  · exact le_trans (by norm_num : (10 : ℕ) ≤ N1) (le_max_left N1 (Nat.ceil (10 * C ^ 3) + 1))
  · intro p hp
    have hpN1 : (10 : ℝ) ^ 15 ≤ (p : ℝ) := by
      have h1 : N1 ≤ p := le_trans (le_max_left N1 (Nat.ceil (10 * C ^ 3) + 1)) hp
      exact_mod_cast h1
    have hpC : 10 * C ^ 3 < (p : ℝ) := by
      have h1 : Nat.ceil (10 * C ^ 3) + 1 ≤ p := le_trans (le_max_right N1 (Nat.ceil (10 * C ^ 3) + 1)) hp
      have h2 : 10 * C ^ 3 ≤ (Nat.ceil (10 * C ^ 3) : ℝ) := Nat.le_ceil (10 * C ^ 3)
      have h3 : (Nat.ceil (10 * C ^ 3) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 15 by norm_num]
    -- Elementary bound log p ≤ 12 * p^(1/12) via log y ≤ y - 1 at y = p^(1/12).
    let y : ℝ := Real.rpow (p : ℝ) ((1 : ℝ) / 12)
    have hy_pos : (0 : ℝ) < y := Real.rpow_pos_of_pos hp_pos ((1 : ℝ) / 12)
    have hy12 : y ^ 12 = (p : ℝ) := by
      change ((p : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = (p : ℝ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
      norm_num
    have hy_ge1 : (1 : ℝ) ≤ y := by
      dsimp only [y]
      exact Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 15 by norm_num]) (by norm_num)
    have hlog_le : Real.log (p : ℝ) ≤ 12 * y := by
      have h1 : Real.log (p : ℝ) = 12 * Real.log y := by
        rw [← hy12, Real.log_pow]
        push_cast
        rfl
      have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
      have he_lt : Real.exp (1 : ℝ) ≤ (p : ℝ) := by
        have he3 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith [show (3 : ℝ) ≤ (10 : ℝ) ^ 15 by norm_num]
      calc (1 : ℝ) = Real.log (Real.exp (1 : ℝ)) := (Real.log_exp 1).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) he_lt
    have hlog6 : 10 * (Real.log (p : ℝ)) ^ 6 ≤ (p : ℝ) := by
      have hy6_ge : (10 : ℝ) * 12 ^ 6 ≤ y ^ 6 := by
        have hsq : ((10 : ℝ) * 12 ^ 6) ^ 2 ≤ (y ^ 6) ^ 2 := by
          have hy6sq : (y ^ 6) ^ 2 = (p : ℝ) := by rw [← hy12]; ring
          rw [hy6sq]
          have hnum : ((10 : ℝ) * 12 ^ 6) ^ 2 ≤ (10 : ℝ) ^ 15 := by norm_num
          linarith
        nlinarith [pow_nonneg (le_of_lt hy_pos) 6]
      have hpow6 : (Real.log (p : ℝ)) ^ 6 ≤ (12 * y) ^ 6 := pow_le_pow_left₀ (by linarith) hlog_le 6
      calc 10 * (Real.log (p : ℝ)) ^ 6
          ≤ 10 * (12 * y) ^ 6 := by linarith
        _ = (10 * 12 ^ 6) * y ^ 6 := by ring
        _ ≤ y ^ 6 * y ^ 6 := mul_le_mul_of_nonneg_right hy6_ge (pow_nonneg (le_of_lt hy_pos) 6)
        _ = y ^ 12 := by ring
        _ = (p : ℝ) := hy12
    have hlog9 : 625 * (Real.log (p : ℝ)) ^ 9 ≤ (p : ℝ) ^ 3 := by
      have hpow9 : (Real.log (p : ℝ)) ^ 9 ≤ (12 * y) ^ 9 := pow_le_pow_left₀ (by linarith) hlog_le 9
      have hy9_le : y ^ 9 ≤ (p : ℝ) := by
        rw [← hy12]
        exact pow_le_pow_right₀ hy_ge1 (by norm_num)
      have hconst : (625 : ℝ) * 12 ^ 9 ≤ (p : ℝ) ^ 2 := by
        have hnum : (625 : ℝ) * 12 ^ 9 ≤ (10 : ℝ) ^ 15 := by norm_num
        have hp_le_p2 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 15 by norm_num]
        linarith
      calc 625 * (Real.log (p : ℝ)) ^ 9
          ≤ 625 * (12 * y) ^ 9 := by linarith
        _ = (625 * 12 ^ 9) * y ^ 9 := by ring
        _ ≤ (p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul hconst hy9_le (pow_nonneg (le_of_lt hy_pos) 9) (by positivity)
        _ = (p : ℝ) ^ 3 := by ring
    have hC3 : 10 * C ^ 3 * (Real.log (p : ℝ)) ^ 6 < (p : ℝ) ^ 4 := by
      have hp2_lt : (p : ℝ) ^ 2 < (p : ℝ) ^ 4 := by
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by linarith [show (1 : ℝ) < (10 : ℝ) ^ 15 by norm_num]
        have hp2_gt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hmul : (10 * C ^ 3) * (Real.log (p : ℝ)) ^ 6 < (p : ℝ) * (p : ℝ) := by
        have hlog6_lt : (Real.log (p : ℝ)) ^ 6 ≤ (p : ℝ) := by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (p : ℝ)) 6]
        have hlog6_pos : (0 : ℝ) < (Real.log (p : ℝ)) ^ 6 := pow_pos (by linarith) 6
        calc (10 * C ^ 3) * (Real.log (p : ℝ)) ^ 6
            < (p : ℝ) * (Real.log (p : ℝ)) ^ 6 := mul_lt_mul_of_pos_right hpC hlog6_pos
          _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hlog6_lt (le_of_lt hp_pos)
      nlinarith
    exact ⟨hlog_ge1, hlog6, hlog9, hC3⟩

/-- Final 3-plane peeling step from r = 13 to r = 16: combining the 13-plane prefix weight bound,
the residual box bound C^2 + C + 1, and uniform product-space Chernoff concentration produces prefix
translations f whose shifted set S(U, f) has convolution weight at most (35(C^2 + C + 1) + 2 e^18
C^17)(log p)^3 against every W_j and every shift v. -/
theorem planePrefix_peel_final_three :
    ∀ (p : ℕ), Nat.Prime p → (10 : ℕ) ≤ p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (1 : ℝ) ≤ Real.log (p : ℝ) →
      (10 : ℝ) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) ≤ (p : ℝ) →
      ∀ (k : ℕ), (k : ℝ) ≤ (Real.log (p : ℝ)) ^ (6 : ℕ) → ∀ (W : Fin k → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (j : Fin k), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ W j x ∧ W j x ≤ C)) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), (∀ (j : Fin k), planeNoncollinearTripleMass p (13 : ℕ) (Nat.le_add_right
      (13 : ℕ) (3 : ℕ)) (W j) U ≤ (1 : ℝ)) → ∀ (F : Fin 16 →
      Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), (Set.ncard (F i) : ℝ) ≤ C * (p : ℝ)) →
      (∀ (i : Fin 16), ∀ (α : ZMod p), ∀ (β : ZMod p), ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨
      β ≠ (0 : ZMod p)) → (Set.ncard (Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) =>
      α * Prod.fst q + β * Prod.snd q = γ ∧ q ∈ F i)) : ℝ) ≤ C) →
      ∀ (f13 : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), (∀ (j : Fin k), ∀ (u : Fin 16 →
      Prod (ZMod p) (ZMod p)), planePrefixWeight p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ))
      (W j) U F f13 u ≤ (2 : ℝ) * (Real.exp (1 : ℝ) ^ (16 : ℕ)) * (C ^ (14 : ℕ)) * ((p : ℝ) ^
      (3 : ℕ))) → ∃ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), ∀ (j : Fin k), ∀ (v : Fin 16 →
      Prod (ZMod p) (ZMod p)), finsum (Set.indicator (Set.ofPred (fun (x : Fin 16 →
      Prod (ZMod p) (ZMod p)) => ∀ (i : Fin 16), (U x) i - f i (fun (t : Fin (Fin.val i)) =>
      (U x) (Fin.mk (Fin.val t) (Nat.lt_trans (Fin.isLt t) (Fin.isLt i)))) ∈ F i)) (fun (x : Fin 16 →
      Prod (ZMod p) (ZMod p)) => W j (v - x))) ≤ ((35 : ℝ) * (C ^ (2 : ℕ) + C + (1 : ℝ)) + (2 : ℝ) *
      (Real.exp (1 : ℝ) ^ (18 : ℕ)) * (C ^ (17 : ℕ))) * ((Real.log (p : ℝ)) ^ (3 : ℕ)) := by
  intro p hp hp10 C hC hlog hlog6 k hk W hW U hU13 F hFcard hFline f13 hf13
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  have hr13 : (13 : ℕ) ≤ 16 := Nat.le_add_right 13 3
  let P := Prod (ZMod p) (ZMod p)
  let P3 := Prod P (Prod P P)
  let V := Fin 16 → P
  let A13 := Fin 13 → P
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge10 : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
  have hlog_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  -- Parameters for the final 3-plane Chernoff invocation.
  let B13 : ℝ := C ^ 2 + C + 1
  let μ16 : ℝ := 2 * Real.exp (1 : ℝ) ^ 16 * C ^ 17
  let Cprime : ℝ := 35 * B13 + 2 * Real.exp (1 : ℝ) ^ 18 * C ^ 17
  let z16 : ℝ := Cprime * (Real.log (p : ℝ)) ^ 3
  have hB13_pos : (0 : ℝ) < B13 := by positivity
  have hμ16_pos : (0 : ℝ) < μ16 := by positivity
  have hz16_ge_e2μ : Real.exp (1 : ℝ) ^ 2 * μ16 ≤ z16 := by
    have hlog3 : (1 : ℝ) ≤ (Real.log (p : ℝ)) ^ 3 := one_le_pow₀ hlog
    have h1 : Real.exp (1 : ℝ) ^ 2 * μ16 = 2 * Real.exp (1 : ℝ) ^ 18 * C ^ 17 := by
      dsimp only [μ16]; ring
    rw [h1]
    dsimp only [z16, Cprime]
    have hnn1 : 0 ≤ 35 * B13 * (Real.log (p : ℝ)) ^ 3 := by positivity
    have hnn2 : 0 ≤ 2 * Real.exp (1 : ℝ) ^ 18 * C ^ 17 := by positivity
    nlinarith
  have hμ16_lt_z16 : μ16 < z16 := by
    have he2 : (1 : ℝ) < Real.exp (1 : ℝ) ^ 2 := by
      have he : (1 : ℝ) < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr zero_lt_one
      nlinarith
    nlinarith
  have hratio_le : (Real.exp (1 : ℝ) * μ16) / z16 ≤ Real.exp (-1 : ℝ) := by
    have hz16_pos : (0 : ℝ) < z16 := lt_trans hμ16_pos hμ16_lt_z16
    rw [Real.exp_neg, div_le_iff₀ hz16_pos]
    have h1 : Real.exp (1 : ℝ) * μ16 = (Real.exp (1 : ℝ))⁻¹ * (Real.exp (1 : ℝ) ^ 2 * μ16) := by
      have hene : Real.exp (1 : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hene]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hz16_ge_e2μ (by positivity)
  have hexpo_ge : 35 * Real.log (p : ℝ) ≤ z16 / B13 := by
    rw [le_div_iff₀ hB13_pos]
    have hlog_le3 : Real.log (p : ℝ) ≤ (Real.log (p : ℝ)) ^ 3 := by
      calc Real.log (p : ℝ) = (Real.log (p : ℝ)) ^ 1 := (pow_one (Real.log (p : ℝ))).symm
        _ ≤ (Real.log (p : ℝ)) ^ 3 := pow_le_pow_right₀ hlog (by norm_num)
    dsimp only [z16, Cprime]
    have hnn : 0 ≤ 2 * Real.exp (1 : ℝ) ^ 18 * C ^ 17 * (Real.log (p : ℝ)) ^ 3 := by positivity
    nlinarith
  -- Index surviving 13-plane prefixes T13, shift triples P^3, and test pairs Fin k × V.
  let T13 : Finset A13 := Finset.univ.filter (fun a => a ∈ planePrefixSet p 13 hr13 F f13)
  let m : ℕ := T13.card
  let Q : ℕ := Fintype.card P3
  let L : ℕ := Fintype.card (Prod (Fin k) V)
  have hQ_eq : Q = p ^ 6 := by
    have h1 : Fintype.card P3 = (p * p) * ((p * p) * (p * p)) := by
      simp [P3, P, Fintype.card_prod, ZMod.card]
    dsimp only [Q]
    rw [h1]; ring
  have hQ_ge1 : 1 ≤ Q := by
    rw [hQ_eq]
    exact Nat.one_le_pow 6 p hp.pos
  have hL_eq : L = k * p ^ 32 := by
    dsimp only [L, V, P]
    rw [Fintype.card_prod, Fintype.card_fin]
    have hV : Fintype.card (Fin 16 → Prod (ZMod p) (ZMod p)) = p ^ 32 := by
      have h1 : Fintype.card (Fin 16 → Prod (ZMod p) (ZMod p)) = (p * p) ^ 16 := by
        simp [Fintype.card_prod, ZMod.card]
      rw [h1]; ring
    rw [hV]
  let eT : Fin m ≃ {a : A13 // a ∈ T13} := (Fintype.equivFinOfCardEq (Fintype.card_coe T13)).symm
  let eP3 : Fin Q ≃ P3 := (Fintype.equivFin P3).symm
  let eL : Fin L ≃ Prod (Fin k) V := (Fintype.equivFin (Prod (Fin k) V)).symm
  let g : Fin L → Fin m → Fin Q → ℝ := fun ℓ idx tidx =>
    let j := (eL ℓ).1
    let u := (eL ℓ).2
    let a := (eT idx).val
    let t := eP3 tidx
    planeThreeBoxMass p (W j) U F u a t.1 t.2.1 t.2.2
  have hg_bounds : ∀ (ℓ : Fin L) (idx : Fin m) (tidx : Fin Q), 0 ≤ g ℓ idx tidx ∧ g ℓ idx tidx ≤ B13 := fun ℓ idx tidx =>
    planeThreeBoxMass_le p hp C hC (W (eL ℓ).1) (hW (eL ℓ).1) U (hU13 (eL ℓ).1) F hFline (eL ℓ).2 (eT idx).val (eP3 tidx).1 (eP3 tidx).2.1 (eP3 tidx).2.2
  have hg_mean : ∀ (ℓ : Fin L),
      Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => ((1 : ℝ) / (Q : ℝ)) * Finset.sum (Finset.univ : Finset (Fin Q)) (fun tidx => g ℓ idx tidx)) ≤ μ16 := by
    intro ℓ
    let j := (eL ℓ).1
    let u := (eL ℓ).2
    let Fprod : ℝ := (Set.ncard (F (13 : Fin 16)) : ℝ) * (Set.ncard (F (14 : Fin 16)) : ℝ) * (Set.ncard (F (15 : Fin 16)) : ℝ)
    have hinner : ∀ idx : Fin m,
        Finset.sum (Finset.univ : Finset (Fin Q)) (fun tidx => g ℓ idx tidx) =
        Fprod * planeFiberMass p 13 hr13 (W j) U (planePrefixProj p 13 hr13 u - (eT idx).val) := by
      intro idx
      have hcomp : Finset.sum (Finset.univ : Finset (Fin Q)) (fun tidx => g ℓ idx tidx) =
          Finset.sum (Finset.univ : Finset P3) (fun t => planeThreeBoxMass p (W j) U F u (eT idx).val t.1 t.2.1 t.2.2) :=
        Equiv.sum_comp eP3 (fun t => planeThreeBoxMass p (W j) U F u (eT idx).val t.1 t.2.1 t.2.2)
      rw [hcomp]
      have hshift := planeThreeBoxMass_shift_sum p hp (W j) U F u (eT idx).val
      rwa [finsum_eq_sum_of_fintype] at hshift
    simp_rw [hinner]
    have hsum_idx : Finset.sum (Finset.univ : Finset (Fin m)) (fun idx =>
        ((1 : ℝ) / (Q : ℝ)) * (Fprod * planeFiberMass p 13 hr13 (W j) U (planePrefixProj p 13 hr13 u - (eT idx).val))) =
        (Fprod / (Q : ℝ)) * planePrefixWeight p 13 hr13 (W j) U F f13 u := by
      have hpull : Finset.sum (Finset.univ : Finset (Fin m)) (fun idx =>
          ((1 : ℝ) / (Q : ℝ)) * (Fprod * planeFiberMass p 13 hr13 (W j) U (planePrefixProj p 13 hr13 u - (eT idx).val))) =
          (Fprod / (Q : ℝ)) * Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => planeFiberMass p 13 hr13 (W j) U (planePrefixProj p 13 hr13 u - (eT idx).val)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro idx hidx; ring
      rw [hpull]
      congr 1
      rw [Equiv.sum_comp eT (fun (a : {a : A13 // a ∈ T13}) => planeFiberMass p 13 hr13 (W j) U (planePrefixProj p 13 hr13 u - a.val))]
      rw [Finset.univ_eq_attach, Finset.sum_attach T13 (fun a => planeFiberMass p 13 hr13 (W j) U (planePrefixProj p 13 hr13 u - a))]
      unfold planePrefixWeight
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ T13)]
      · apply Finset.sum_congr rfl; intro a ha
        simp only [T13, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Set.indicator_of_mem ha]
      · intro a ha hnot
        simp only [T13, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [Set.indicator_of_notMem hnot]
    rw [hsum_idx]
    have hW13_nn : 0 ≤ planePrefixWeight p 13 hr13 (W j) U F f13 u := by
      unfold planePrefixWeight
      rw [finsum_eq_sum_of_fintype]
      apply Finset.sum_nonneg; intro a ha
      by_cases h : a ∈ planePrefixSet p 13 hr13 F f13
      · rw [Set.indicator_of_mem h]
        unfold planeFiberMass
        rw [finsum_eq_sum_of_fintype]
        apply Finset.sum_nonneg; intro x hx
        by_cases hx' : planePrefixProj p 13 hr13 (U x) = planePrefixProj p 13 hr13 u - a
        · rw [Set.indicator_of_mem hx']; exact (hW j x).1
        · rw [Set.indicator_of_notMem hx']
      · rw [Set.indicator_of_notMem h]
    have hQ_cast : (Q : ℝ) = (p : ℝ) ^ 6 := by exact_mod_cast hQ_eq
    have hFprod_le : Fprod ≤ C ^ 3 * (p : ℝ) ^ 3 := by
      have h13 := hFcard (13 : Fin 16)
      have h14 := hFcard (14 : Fin 16)
      have h15 := hFcard (15 : Fin 16)
      have h12 : (Set.ncard (F (13 : Fin 16)) : ℝ) * (Set.ncard (F (14 : Fin 16)) : ℝ) ≤ (C * (p : ℝ)) * (C * (p : ℝ)) :=
        mul_le_mul h13 h14 (Nat.cast_nonneg (Set.ncard (F (14 : Fin 16)))) (by positivity)
      calc Fprod ≤ ((C * (p : ℝ)) * (C * (p : ℝ))) * (C * (p : ℝ)) :=
            mul_le_mul h12 h15 (Nat.cast_nonneg (Set.ncard (F (15 : Fin 16)))) (by positivity)
        _ = C ^ 3 * (p : ℝ) ^ 3 := by ring
    have hfrac : Fprod / (Q : ℝ) ≤ C ^ 3 / (p : ℝ) ^ 3 := by
      rw [hQ_cast, div_le_div_iff₀ (pow_pos hp_pos 6) (pow_pos hp_pos 3)]
      calc Fprod * (p : ℝ) ^ 3
          ≤ (C ^ 3 * (p : ℝ) ^ 3) * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hFprod_le (by positivity)
        _ = C ^ 3 * (p : ℝ) ^ 6 := by ring
    calc (Fprod / (Q : ℝ)) * planePrefixWeight p 13 hr13 (W j) U F f13 u
        ≤ (C ^ 3 / (p : ℝ) ^ 3) * (2 * Real.exp (1 : ℝ) ^ 16 * C ^ 14 * (p : ℝ) ^ 3) :=
          mul_le_mul hfrac (hf13 j u) hW13_nn (by positivity)
      _ = μ16 := by
          dsimp only [μ16]
          field_simp [ne_of_gt hp_pos]
  have hthresh : (L : ℝ) * Real.rpow ((Real.exp (1 : ℝ) * μ16) / z16) (z16 / B13) < (1 : ℝ) := by
    have hz16_pos : (0 : ℝ) < z16 := lt_trans hμ16_pos hμ16_lt_z16
    have hrpow_le : Real.rpow ((Real.exp (1 : ℝ) * μ16) / z16) (z16 / B13) ≤ ((p : ℝ) ^ 35)⁻¹ := by
      have h1 : Real.rpow ((Real.exp (1 : ℝ) * μ16) / z16) (z16 / B13) ≤ Real.rpow (Real.exp (-1 : ℝ)) (z16 / B13) :=
        Real.rpow_le_rpow (by positivity) hratio_le (div_nonneg (le_of_lt hz16_pos) (le_of_lt hB13_pos))
      have he_le1 : Real.exp (-1 : ℝ) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : Real.rpow (Real.exp (-1 : ℝ)) (z16 / B13) ≤ Real.rpow (Real.exp (-1 : ℝ)) (35 * Real.log (p : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos (-1 : ℝ)) he_le1 hexpo_ge
      have h3 : Real.rpow (Real.exp (-1 : ℝ)) (35 * Real.log (p : ℝ)) = ((p : ℝ) ^ 35)⁻¹ := by
        change (Real.exp (-1 : ℝ)) ^ (35 * Real.log (p : ℝ)) = ((p : ℝ) ^ 35)⁻¹
        rw [Real.rpow_def_of_pos (Real.exp_pos (-1 : ℝ)), Real.log_exp]
        have heq : (-1 : ℝ) * (35 * Real.log (p : ℝ)) = -((35 : ℕ) * Real.log (p : ℝ)) := by push_cast; ring
        rw [heq, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hp_pos]
      exact le_trans h1 (by rw [← h3]; exact h2)
    have hstep : (L : ℝ) * Real.rpow ((Real.exp (1 : ℝ) * μ16) / z16) (z16 / B13) ≤ (L : ℝ) * ((p : ℝ) ^ 35)⁻¹ :=
      mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg L)
    have hlt1 : (L : ℝ) * ((p : ℝ) ^ 35)⁻¹ < (1 : ℝ) := by
      rw [hL_eq]; push_cast
      have hmul : (k : ℝ) * (p : ℝ) ^ 32 * ((p : ℝ) ^ 35)⁻¹ = (k : ℝ) / (p : ℝ) ^ 3 := by
        have hp35 : (p : ℝ) ^ 35 = (p : ℝ) ^ 32 * (p : ℝ) ^ 3 := by ring
        rw [hp35]; field_simp [ne_of_gt hp_pos]
      rw [hmul, div_lt_one (pow_pos hp_pos 3)]
      have hp2 : (100 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have hp_lt_p3 : (p : ℝ) < (p : ℝ) ^ 3 := by nlinarith
      linarith
    exact lt_of_le_of_lt hstep hlt1
  -- Apply uniform product-space Chernoff to select the final three shift functions on T13.
  obtain ⟨ω, hω⟩ := uniform_product_exists_small_sum m Q hQ_ge1 L B13 hB13_pos μ16 hμ16_pos z16 hμ16_lt_z16 g hg_bounds hg_mean hthresh
  let tTriple : A13 → P3 := fun a =>
    if ha : a ∈ T13 then eP3 (ω (eT.symm ⟨a, ha⟩)) else ((0, 0), ((0, 0), (0, 0)))
  let f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → P) → P := fun i₀ b =>
    if h13 : i₀.val < 13 then f13 i₀ b
    else if h13eq : i₀.val = 13 then (tTriple (fun t => b ⟨t.val, by omega⟩)).1
    else if h14eq : i₀.val = 14 then (tTriple (fun t => b ⟨t.val, by omega⟩)).2.1
    else (tTriple (fun t => b ⟨t.val, by omega⟩)).2.2
  use f
  intro j v
  let u : V := U v
  let S : Set V := Set.ofPred (fun x => ∀ (i : Fin 16),
    (U x) i - f i (fun (t : Fin (Fin.val i)) => (U x) (Fin.mk (Fin.val t) (Nat.lt_trans (Fin.isLt t) (Fin.isLt i)))) ∈ F i)
  -- Change of variable z = U (v - x) identifies the convolution sum with ∑_{a ∈ T13} planeThreeBoxMass.
  let eZ : V ≃ V :=
    { toFun := fun z => v - U.symm z
      invFun := fun x => U (v - x)
      left_inv := fun z => by
        dsimp only
        rw [sub_sub_cancel, LinearEquiv.apply_symm_apply]
      right_inv := fun x => by
        dsimp only
        rw [LinearEquiv.symm_apply_apply, sub_sub_cancel] }
  have hconv : finsum (Set.indicator S (fun x => W j (v - x))) =
      Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => g (eL.symm (j, u)) idx (ω idx)) := by
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp eZ (Set.indicator S (fun x => W j (v - x)))]
    have hmem_iff : ∀ z : V, eZ z ∈ S ↔
        planePrefixProj p 13 hr13 (u - z) ∈ T13 ∧
        u (13 : Fin 16) - z (13 : Fin 16) - (tTriple (planePrefixProj p 13 hr13 (u - z))).1 ∈ F (13 : Fin 16) ∧
        u (14 : Fin 16) - z (14 : Fin 16) - (tTriple (planePrefixProj p 13 hr13 (u - z))).2.1 ∈ F (14 : Fin 16) ∧
        u (15 : Fin 16) - z (15 : Fin 16) - (tTriple (planePrefixProj p 13 hr13 (u - z))).2.2 ∈ F (15 : Fin 16) := by
      intro z
      have hUz : U (eZ z) = u - z := by
        change U (v - U.symm z) = u - z
        rw [map_sub, LinearEquiv.apply_symm_apply]
      simp only [S, Set.mem_ofPred_eq, hUz]
      constructor
      · intro hall
        have hTpart : planePrefixProj p 13 hr13 (u - z) ∈ T13 := by
          dsimp only [T13]
          rw [Finset.mem_filter]
          constructor
          · exact Finset.mem_univ (planePrefixProj p 13 hr13 (u - z))
          · intro i
            have hi := hall ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr13⟩
            dsimp only [f] at hi
            rw [dite_eq_left i.isLt] at hi
            exact hi
        have h13part : u (13 : Fin 16) - z (13 : Fin 16) - (tTriple (planePrefixProj p 13 hr13 (u - z))).1 ∈ F (13 : Fin 16) := by
          have h13 := hall (13 : Fin 16)
          dsimp only [f] at h13
          rw [dite_eq_right (by decide : ¬((13 : Fin 16).val < 13)), dite_eq_left (by decide : (13 : Fin 16).val = 13)] at h13
          exact h13
        have h14part : u (14 : Fin 16) - z (14 : Fin 16) - (tTriple (planePrefixProj p 13 hr13 (u - z))).2.1 ∈ F (14 : Fin 16) := by
          have h14 := hall (14 : Fin 16)
          dsimp only [f] at h14
          rw [dite_eq_right (by decide : ¬((14 : Fin 16).val < 13)),
              dite_eq_right (by decide : ¬((14 : Fin 16).val = 13)),
              dite_eq_left (by decide : (14 : Fin 16).val = 14)] at h14
          exact h14
        have h15part : u (15 : Fin 16) - z (15 : Fin 16) - (tTriple (planePrefixProj p 13 hr13 (u - z))).2.2 ∈ F (15 : Fin 16) := by
          have h15 := hall (15 : Fin 16)
          dsimp only [f] at h15
          rw [dite_eq_right (by decide : ¬((15 : Fin 16).val < 13)),
              dite_eq_right (by decide : ¬((15 : Fin 16).val = 13)),
              dite_eq_right (by decide : ¬((15 : Fin 16).val = 14))] at h15
          exact h15
        exact ⟨hTpart, h13part, h14part, h15part⟩
      · rintro ⟨hT, h13, h14, h15⟩ i
        by_cases hi13 : i.val < 13
        · dsimp only [T13] at hT
          rw [Finset.mem_filter] at hT
          have hT' : ∀ (t : Fin 13), planePrefixProj p 13 hr13 (u - z) t - f13 ⟨t.val, Nat.lt_of_lt_of_le t.isLt hr13⟩ (fun s => planePrefixProj p 13 hr13 (u - z) ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩) ∈ F ⟨t.val, Nat.lt_of_lt_of_le t.isLt hr13⟩ := hT.2
          have hi := hT' ⟨i.val, hi13⟩
          dsimp only [f]
          rw [dite_eq_left hi13]
          exact hi
        · have hi_cases : i = (13 : Fin 16) ∨ i = (14 : Fin 16) ∨ i = (15 : Fin 16) := by
            have hlt := i.isLt
            have hv : i.val = 13 ∨ i.val = 14 ∨ i.val = 15 := by omega
            rcases hv with h | h | h
            · left; exact Fin.ext h
            · right; left; exact Fin.ext h
            · right; right; exact Fin.ext h
          rcases hi_cases with rfl | rfl | rfl
          · dsimp only [f]
            rw [dite_eq_right (by decide : ¬((13 : Fin 16).val < 13)), dite_eq_left (by decide : (13 : Fin 16).val = 13)]
            exact h13
          · dsimp only [f]
            rw [dite_eq_right (by decide : ¬((14 : Fin 16).val < 13)),
                dite_eq_right (by decide : ¬((14 : Fin 16).val = 13)),
                dite_eq_left (by decide : (14 : Fin 16).val = 14)]
            exact h14
          · dsimp only [f]
            rw [dite_eq_right (by decide : ¬((15 : Fin 16).val < 13)),
                dite_eq_right (by decide : ¬((15 : Fin 16).val = 13)),
                dite_eq_right (by decide : ¬((15 : Fin 16).val = 14))]
            exact h15
    have hfib_part : Finset.sum (Finset.univ : Finset V) (fun z => Set.indicator S (fun x => W j (v - x)) (eZ z)) =
        Finset.sum T13 (fun a => planeThreeBoxMass p (W j) U F u a (tTriple a).1 (tTriple a).2.1 (tTriple a).2.2) := by
      have h1 : ∀ a ∈ T13, planeThreeBoxMass p (W j) U F u a (tTriple a).1 (tTriple a).2.1 (tTriple a).2.2 =
          Finset.sum (Finset.univ : Finset V) (fun z =>
            if planePrefixProj p 13 hr13 (u - z) = a then Set.indicator S (fun x => W j (v - x)) (eZ z) else 0) := by
        intro a ha
        unfold planeThreeBoxMass
        rw [finsum_eq_sum_of_fintype]
        apply Finset.sum_congr rfl; intro z hz
        have hproj_sub : planePrefixProj p 13 hr13 (u - z) = a ↔ planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a := by
          have hlin : planePrefixProj p 13 hr13 (u - z) = planePrefixProj p 13 hr13 u - planePrefixProj p 13 hr13 z := by
            funext t; rfl
          rw [hlin]
          constructor
          · intro h; exact eq_sub_of_add_eq (add_eq_of_eq_sub' h.symm)
          · intro h; rw [h, sub_sub_cancel]
        by_cases hpa : planePrefixProj p 13 hr13 (u - z) = a
        · rw [ite_eq_left hpa]
          have hpa' := hproj_sub.mp hpa
          by_cases hbox : u (13 : Fin 16) - z (13 : Fin 16) - (tTriple a).1 ∈ F (13 : Fin 16) ∧
              u (14 : Fin 16) - z (14 : Fin 16) - (tTriple a).2.1 ∈ F (14 : Fin 16) ∧
              u (15 : Fin 16) - z (15 : Fin 16) - (tTriple a).2.2 ∈ F (15 : Fin 16)
          · have hcond1 : planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
                u (13 : Fin 16) - z (13 : Fin 16) - (tTriple a).1 ∈ F (13 : Fin 16) ∧
                u (14 : Fin 16) - z (14 : Fin 16) - (tTriple a).2.1 ∈ F (14 : Fin 16) ∧
                u (15 : Fin 16) - z (15 : Fin 16) - (tTriple a).2.2 ∈ F (15 : Fin 16) := ⟨hpa', hbox⟩
            have hzS : eZ z ∈ S := (hmem_iff z).mpr (by rw [hpa]; exact ⟨ha, hbox⟩)
            rw [Set.indicator_of_mem hcond1, Set.indicator_of_mem hzS]
            change W j (U.symm z) = W j (v - (v - U.symm z))
            rw [sub_sub_cancel]
          · have hnot1 : ¬(planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
                u (13 : Fin 16) - z (13 : Fin 16) - (tTriple a).1 ∈ F (13 : Fin 16) ∧
                u (14 : Fin 16) - z (14 : Fin 16) - (tTriple a).2.1 ∈ F (14 : Fin 16) ∧
                u (15 : Fin 16) - z (15 : Fin 16) - (tTriple a).2.2 ∈ F (15 : Fin 16)) := fun h => hbox h.2
            have hznotS : ¬(eZ z ∈ S) := by
              intro hzS
              have h2 := (hmem_iff z).mp hzS
              rw [hpa] at h2
              exact hbox h2.2
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hznotS]
        · rw [ite_eq_right hpa]
          have hnot1 : ¬(planePrefixProj p 13 hr13 z = planePrefixProj p 13 hr13 u - a ∧
              u (13 : Fin 16) - z (13 : Fin 16) - (tTriple a).1 ∈ F (13 : Fin 16) ∧
              u (14 : Fin 16) - z (14 : Fin 16) - (tTriple a).2.1 ∈ F (14 : Fin 16) ∧
              u (15 : Fin 16) - z (15 : Fin 16) - (tTriple a).2.2 ∈ F (15 : Fin 16)) := fun h => hpa (hproj_sub.mpr h.1)
          exact Set.indicator_of_notMem hnot1 (fun z' => W j (U.symm z'))
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z hz
      by_cases hT : planePrefixProj p 13 hr13 (u - z) ∈ T13
      · rw [Finset.sum_ite_eq, ite_eq_left hT]
      · rw [Finset.sum_ite_eq, ite_eq_right hT]
        have hnotS : ¬(eZ z ∈ S) := fun hzS => hT ((hmem_iff z).mp hzS).1
        exact Set.indicator_of_notMem hnotS (fun x => W j (v - x))
    rw [hfib_part]
    rw [← Finset.sum_attach T13 (fun a => planeThreeBoxMass p (W j) U F u a (tTriple a).1 (tTriple a).2.1 (tTriple a).2.2)]
    rw [← Finset.univ_eq_attach, ← Equiv.sum_comp eT (fun (a : {a : A13 // a ∈ T13}) =>
      planeThreeBoxMass p (W j) U F u a.val (tTriple a.val).1 (tTriple a.val).2.1 (tTriple a.val).2.2)]
    apply Finset.sum_congr rfl; intro idx hidx
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    have ht_eq : tTriple (eT idx).val = eP3 (ω idx) := by
      dsimp only [tTriple]
      rw [dite_eq_left (eT idx).property]
      have hsymm : eT.symm ⟨(eT idx).val, (eT idx).property⟩ = idx := by
        apply eT.injective; rw [Equiv.apply_symm_apply]
      rw [hsymm]
    rw [ht_eq]
  rw [hconv]
  exact le_of_lt (hω (eL.symm (j, u)))

/-- Single-plane prefix-translation peeling step from r to r + 1 (5 ≤ r ≤ 12): given prefix
translations f achieving prefix weight at most A p^(16 - r) uniformly, there exist updated
translations f' achieving prefix weight at most (e^2 C A) p^(15 - r) uniformly. -/
theorem planePrefix_peel_step :
    ∀ (p : ℕ), Nat.Prime p → (10 : ℕ) ≤ p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (1 : ℝ) ≤ Real.log (p : ℝ) →
      (10 : ℝ) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) ≤ (p : ℝ) →
      (625 : ℝ) * ((Real.log (p : ℝ)) ^ (9 : ℕ)) ≤ (p : ℝ) ^ (3 : ℕ) →
      ∀ (k : ℕ), (k : ℝ) ≤ (Real.log (p : ℝ)) ^ (6 : ℕ) → ∀ (W : Fin k → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (j : Fin k), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ W j x ∧ W j x ≤ C) ∧ finsum (W j) ≤ C * ((p : ℝ) ^ (16 : ℕ))) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), (∀ (j : Fin k), planeFiberVar p (5 : ℕ) (Nat.le_add_right (5 : ℕ)
      (11 : ℕ)) (W j) U ≤ (10 : ℝ) * (C ^ (2 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^
      (16 : ℕ)) ∧ ∀ (s : ℕ), (6 : ℕ) ≤ s → s ≤ (12 : ℕ) →
      ∀ (hs : s ≤ (16 : ℕ)), planeNoncollinearTripleMass p s hs (W j) U ≤
      (10 : ℝ) * (C ^ (3 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^ (48 - 4 * s))) →
      ∀ (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), (Set.ncard (F i) : ℝ) ≤
      C * (p : ℝ)) → ∀ (r : ℕ), (5 : ℕ) ≤ r → r ≤ (12 : ℕ) → ∀ (hr : r ≤ (16 : ℕ)),
      ∀ (hr1 : r + (1 : ℕ) ≤ (16 : ℕ)), ∀ (A : ℝ), (2 : ℝ) * (C ^ (6 : ℕ)) ≤ A →
      ∀ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), (∀ (j : Fin k), ∀ (u : Fin 16 →
      Prod (ZMod p) (ZMod p)), planePrefixWeight p r hr (W j) U F f u ≤ A * ((p : ℝ) ^ (16 - r))) →
      ∃ (f' : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)),
      ∀ (j : Fin k), ∀ (u : Fin 16 → Prod (ZMod p) (ZMod p)),
      planePrefixWeight p (r + (1 : ℕ)) hr1 (W j) U F f' u ≤
      (Real.exp (1 : ℝ) ^ (2 : ℕ) * C * A) * ((p : ℝ) ^ (15 - r)) := by
  intro p hp hp10 C hC hlog hlog6 hlog9 k hk W hW U hU F hFcard r hr5 hr12 hr hr1 A hA f hf
  have : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let P := Prod (ZMod p) (ZMod p)
  let V := Fin 16 → P
  let Ar := Fin r → P
  let Ar1 := Fin (r + 1) → P
  have hCpos : (0 : ℝ) < C := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge10 : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
  have hlog_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hA_pos : (0 : ℝ) < A := by
    have h1 : (0 : ℝ) < 2 * C ^ 6 := by positivity
    linarith
  let μ : ℝ := C * A * (p : ℝ) ^ (15 - r)
  let z : ℝ := Real.exp (1 : ℝ) ^ 2 * μ
  let Bstar : ℝ := z / (35 * Real.log (p : ℝ))
  have hμ_pos : (0 : ℝ) < μ := by positivity
  have hz_pos : (0 : ℝ) < z := by positivity
  have hμz : μ < z := by
    have he2 : (1 : ℝ) < Real.exp (1 : ℝ) ^ 2 := by
      have he : (1 : ℝ) < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr zero_lt_one
      nlinarith
    dsimp only [z]
    nlinarith
  have hBstar_pos : (0 : ℝ) < Bstar := div_pos hz_pos (by positivity)
  have hfib_le_B : ∀ (j : Fin k) (a : Ar), planeFiberMass p r hr (W j) U a ≤ Bstar := fun j a =>
    planeFiberMass_peel_uniform_bound p hp hp10 C hC hlog hlog6 hlog9 (W j) (hW j).1 (hW j).2 U (hU j).1 (hU j).2 r hr5 hr12 hr A hA a
  have hfib_sum : ∀ (j : Fin k) (c : Ar),
      Finset.sum (Finset.univ : Finset P) (fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc c ar)) =
      planeFiberMass p r hr (W j) U c := by
    intro j c
    have h1 := planeFiberMass_snoc_sum p hp r hr hr1 (W j) U c
    rwa [finsum_eq_sum_of_fintype] at h1
  -- Set up finite product-space indices for surviving prefixes Tr, shifts P, and test pairs (j, u).
  let Tr : Finset Ar := Finset.univ.filter (fun b => b ∈ planePrefixSet p r hr F f)
  let Fr : Finset P := Finset.univ.filter (fun q => q ∈ F ⟨r, hr1⟩)
  have hFr_card : (Fr.card : ℝ) ≤ C * (p : ℝ) := by
    have hnc : Fr.card = Set.ncard (F ⟨r, hr1⟩) := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext q; simp [Fr]
    rw [hnc]
    exact hFcard ⟨r, hr1⟩
  let m : ℕ := Tr.card
  let Q : ℕ := Fintype.card P
  let L : ℕ := Fintype.card (Prod (Fin k) V)
  have hQ_eq : Q = p ^ 2 := by
    dsimp only [Q, P]
    rw [Fintype.card_prod, ZMod.card, sq]
  have hQ_ge1 : 1 ≤ Q := by
    rw [hQ_eq]
    exact Nat.one_le_pow 2 p hp.pos
  have hL_eq : L = k * p ^ 32 := by
    dsimp only [L, V, P]
    rw [Fintype.card_prod, Fintype.card_fin]
    have hV : Fintype.card (Fin 16 → Prod (ZMod p) (ZMod p)) = p ^ 32 := by
      have h1 : Fintype.card (Fin 16 → Prod (ZMod p) (ZMod p)) = (p * p) ^ 16 := by
        simp [Fintype.card_prod, ZMod.card]
      rw [h1]; ring
    rw [hV]
  let eT : Fin m ≃ {b : Ar // b ∈ Tr} := (Fintype.equivFinOfCardEq (Fintype.card_coe Tr)).symm
  let eP : Fin Q ≃ P := (Fintype.equivFin P).symm
  let eL : Fin L ≃ Prod (Fin k) V := (Fintype.equivFin (Prod (Fin k) V)).symm
  let g : Fin L → Fin m → Fin Q → ℝ := fun ℓ idx tidx =>
    let j := (eL ℓ).1
    let u := (eL ℓ).2
    let b := (eT idx).val
    let t := eP tidx
    Finset.sum Fr (fun q => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) (u ⟨r, hr1⟩ - t - q)))
  have hg_bounds : ∀ (ℓ : Fin L) (idx : Fin m) (tidx : Fin Q), 0 ≤ g ℓ idx tidx ∧ g ℓ idx tidx ≤ Bstar := by
    intro ℓ idx tidx
    let j := (eL ℓ).1
    let u := (eL ℓ).2
    let b := (eT idx).val
    let t := eP tidx
    have hμ_nn : ∀ ar : P, 0 ≤ planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar) := by
      intro ar
      unfold planeFiberMass
      rw [finsum_eq_sum_of_fintype]
      apply Finset.sum_nonneg
      intro x hx
      by_cases h : planePrefixProj p (r + 1) hr1 (U x) = Fin.snoc (planePrefixProj p r hr u - b) ar
      · rw [Set.indicator_of_mem h]; exact ((hW j).1 x).1
      · rw [Set.indicator_of_notMem h]
    constructor
    · exact Finset.sum_nonneg (fun q hq => hμ_nn (u ⟨r, hr1⟩ - t - q))
    · let shiftQ : P → P := fun q => u ⟨r, hr1⟩ - t - q
      have hinj : Function.Injective shiftQ := by
        intro q₁ q₂ hq
        dsimp only [shiftQ] at hq
        exact sub_right_inj.mp hq
      have hle_fib : g ℓ idx tidx ≤ planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - b) := by
        dsimp only [g]
        have h1 : Finset.sum Fr (fun q => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) (shiftQ q))) =
            Finset.sum (Fr.image shiftQ) (fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar)) :=
          (Finset.sum_image (f := fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar)) (fun q₁ hq₁ q₂ hq₂ h => hinj h)).symm
        rw [h1]
        calc Finset.sum (Fr.image shiftQ) (fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar))
            ≤ Finset.sum (Finset.univ : Finset P) (fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar)) :=
              Finset.sum_le_univ_sum_of_nonneg hμ_nn
          _ = planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - b) := hfib_sum j (planePrefixProj p r hr u - b)
      exact le_trans hle_fib (hfib_le_B j (planePrefixProj p r hr u - b))
  have hg_mean : ∀ (ℓ : Fin L),
      Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => ((1 : ℝ) / (Q : ℝ)) * Finset.sum (Finset.univ : Finset (Fin Q)) (fun tidx => g ℓ idx tidx)) ≤ μ := by
    intro ℓ
    let j := (eL ℓ).1
    let u := (eL ℓ).2
    have hinner : ∀ idx : Fin m,
        Finset.sum (Finset.univ : Finset (Fin Q)) (fun tidx => g ℓ idx tidx) =
        (Fr.card : ℝ) * planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - (eT idx).val) := by
      intro idx
      let b := (eT idx).val
      have hcomp : Finset.sum (Finset.univ : Finset (Fin Q)) (fun tidx => g ℓ idx tidx) =
          Finset.sum (Finset.univ : Finset P) (fun t => Finset.sum Fr (fun q =>
            planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) (u ⟨r, hr1⟩ - t - q)))) :=
        Equiv.sum_comp eP (fun t => Finset.sum Fr (fun q =>
          planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) (u ⟨r, hr1⟩ - t - q))))
      rw [hcomp, Finset.sum_comm]
      have hq_const : ∀ q ∈ Fr,
          Finset.sum (Finset.univ : Finset P) (fun t => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) (u ⟨r, hr1⟩ - t - q))) =
          planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - b) := by
        intro q hq
        let eShift : P ≃ P :=
          { toFun := fun t => u ⟨r, hr1⟩ - t - q
            invFun := fun ar => u ⟨r, hr1⟩ - ar - q
            left_inv := fun t => by
              dsimp only
              rw [sub_sub, sub_add_cancel, sub_sub_cancel]
            right_inv := fun ar => by
              dsimp only
              rw [sub_sub, sub_add_cancel, sub_sub_cancel] }
        have hcomp2 : Finset.sum (Finset.univ : Finset P) (fun t => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) (u ⟨r, hr1⟩ - t - q))) =
            Finset.sum (Finset.univ : Finset P) (fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar)) :=
          Equiv.sum_comp eShift (fun ar => planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - b) ar))
        rw [hcomp2]
        exact hfib_sum j (planePrefixProj p r hr u - b)
      rw [Finset.sum_congr rfl hq_const, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner]
    have hsum_idx : Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => ((1 : ℝ) / (Q : ℝ)) * ((Fr.card : ℝ) * planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - (eT idx).val))) =
        ((Fr.card : ℝ) / (Q : ℝ)) * planePrefixWeight p r hr (W j) U F f u := by
      have hpull : Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => ((1 : ℝ) / (Q : ℝ)) * ((Fr.card : ℝ) * planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - (eT idx).val))) =
          ((Fr.card : ℝ) / (Q : ℝ)) * Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - (eT idx).val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro idx hidx; ring
      rw [hpull]
      congr 1
      rw [Equiv.sum_comp eT (fun (b : {b : Ar // b ∈ Tr}) => planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - b.val))]
      rw [Finset.univ_eq_attach, Finset.sum_attach Tr (fun b => planeFiberMass p r hr (W j) U (planePrefixProj p r hr u - b))]
      unfold planePrefixWeight
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ Tr)]
      · apply Finset.sum_congr rfl
        intro b hb
        simp only [Tr, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Set.indicator_of_mem hb]
      · intro b hb hnot
        simp only [Tr, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [Set.indicator_of_notMem hnot]
    rw [hsum_idx]
    have hWr_nn : 0 ≤ planePrefixWeight p r hr (W j) U F f u := by
      unfold planePrefixWeight
      rw [finsum_eq_sum_of_fintype]
      apply Finset.sum_nonneg
      intro b hb
      by_cases h : b ∈ planePrefixSet p r hr F f
      · rw [Set.indicator_of_mem h]
        unfold planeFiberMass
        rw [finsum_eq_sum_of_fintype]
        apply Finset.sum_nonneg; intro x hx
        by_cases hx' : planePrefixProj p r hr (U x) = planePrefixProj p r hr u - b
        · rw [Set.indicator_of_mem hx']; exact ((hW j).1 x).1
        · rw [Set.indicator_of_notMem hx']
      · rw [Set.indicator_of_notMem h]
    have hQ_cast : (Q : ℝ) = (p : ℝ) ^ 2 := by exact_mod_cast hQ_eq
    have hfrac : (Fr.card : ℝ) / (Q : ℝ) ≤ C / (p : ℝ) := by
      rw [hQ_cast, div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]
      calc (Fr.card : ℝ) * (p : ℝ) ≤ (C * (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right hFr_card (le_of_lt hp_pos)
        _ = C * (p : ℝ) ^ 2 := by ring
    calc ((Fr.card : ℝ) / (Q : ℝ)) * planePrefixWeight p r hr (W j) U F f u
        ≤ (C / (p : ℝ)) * (A * (p : ℝ) ^ (16 - r)) :=
          mul_le_mul hfrac (hf j u) hWr_nn (by positivity)
      _ = C * A * (p : ℝ) ^ (15 - r) := by
          have hexp : (p : ℝ) ^ (16 - r) = (p : ℝ) ^ (15 - r) * (p : ℝ) := by
            rw [← pow_succ]
            congr 1; omega
          rw [hexp]
          field_simp [ne_of_gt hp_pos]
  have hthresh : (L : ℝ) * Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / Bstar) < (1 : ℝ) := by
    have hbase : (Real.exp (1 : ℝ) * μ) / z = Real.exp (-1 : ℝ) := by
      dsimp only [z]
      rw [Real.exp_neg]
      have hμne : μ ≠ 0 := ne_of_gt hμ_pos
      have hene : Real.exp (1 : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hμne, hene]
    have hexpo : z / Bstar = 35 * Real.log (p : ℝ) := by
      dsimp only [Bstar]
      field_simp [ne_of_gt hz_pos, ne_of_gt hlog_pos]
    have hrpow : Real.rpow (Real.exp (-1 : ℝ)) (35 * Real.log (p : ℝ)) = ((p : ℝ) ^ 35)⁻¹ := by
      change (Real.exp (-1 : ℝ)) ^ (35 * Real.log (p : ℝ)) = ((p : ℝ) ^ 35)⁻¹
      rw [Real.rpow_def_of_pos (Real.exp_pos (-1 : ℝ)), Real.log_exp]
      have h1 : (-1 : ℝ) * (35 * Real.log (p : ℝ)) = -((35 : ℕ) * Real.log (p : ℝ)) := by push_cast; ring
      rw [h1, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hp_pos]
    rw [hbase, hexpo, hrpow, hL_eq]
    push_cast
    have hmul : (k : ℝ) * (p : ℝ) ^ 32 * ((p : ℝ) ^ 35)⁻¹ = (k : ℝ) / (p : ℝ) ^ 3 := by
      have hp35 : (p : ℝ) ^ 35 = (p : ℝ) ^ 32 * (p : ℝ) ^ 3 := by ring
      rw [hp35]
      field_simp [ne_of_gt hp_pos]
    rw [hmul, div_lt_one (pow_pos hp_pos 3)]
    have hp2 : (100 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hp_lt_p3 : (p : ℝ) < (p : ℝ) ^ 3 := by nlinarith
    linarith
  -- Invoke the product-space Chernoff wrapper to select shifts ω on Tr.
  obtain ⟨ω, hω⟩ := uniform_product_exists_small_sum m Q hQ_ge1 L Bstar hBstar_pos μ hμ_pos z hμz g hg_bounds hg_mean hthresh
  let f' : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → P) → P := fun i₀ b =>
    if h : i₀.val = r then
      let b' : Ar := fun t => b ⟨t.val, by omega⟩
      if hb : b' ∈ Tr then eP (ω (eT.symm ⟨b', hb⟩)) else (0, 0)
    else f i₀ b
  use f'
  intro j u
  let Tr1 : Finset Ar1 := Finset.univ.filter (fun b1 => b1 ∈ planePrefixSet p (r + 1) hr1 F f')
  have hmem_Tr1 : ∀ (b1 : Ar1), b1 ∈ Tr1 ↔
      ∃ (hb : (fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) ∈ Tr),
        b1 (Fin.last r) - eP (ω (eT.symm ⟨fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, hb⟩)) ∈ Fr := by
    intro b1
    let b : Ar := fun t => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    have hb_iff : b ∈ Tr ↔ ∀ (i : Fin r),
        b1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
          f' ⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) hr1⟩ (fun t => b1 ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_of_lt i.isLt)⟩) ∈
          F ⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) hr1⟩ := by
      dsimp only [Tr]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, planePrefixSet]
      apply forall_congr'
      intro i
      have hne : (⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) hr1⟩ : Fin 16).val ≠ r := by
        dsimp only; omega
      dsimp only [f']
      rw [dite_eq_right hne]
    constructor
    · intro h1
      dsimp only [Tr1] at h1
      rw [Finset.mem_filter] at h1
      have h1' : ∀ (i : Fin (r + 1)), b1 i - f' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr1⟩ (fun t => b1 ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) ∈ F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr1⟩ := h1.2
      have hb : b ∈ Tr := hb_iff.mpr (fun i => h1' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      use hb
      have hlast := h1' (Fin.last r)
      dsimp only [Fr]
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ (b1 (Fin.last r) - eP (ω (eT.symm ⟨b, hb⟩)))
      · dsimp only [f'] at hlast
        have heq_r : (⟨(Fin.last r).val, Nat.lt_of_lt_of_le (Fin.last r).isLt hr1⟩ : Fin 16).val = r := rfl
        rw [dite_eq_left heq_r, dite_eq_left hb] at hlast
        exact hlast
    · rintro ⟨hb, hq⟩
      dsimp only [Tr1]
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ b1
      · intro i
        induction i using Fin.lastCases with
        | last =>
          dsimp only [Fr] at hq
          rw [Finset.mem_filter] at hq
          dsimp only [f']
          have heq_r : (⟨(Fin.last r).val, Nat.lt_of_lt_of_le (Fin.last r).isLt hr1⟩ : Fin 16).val = r := rfl
          rw [dite_eq_left heq_r, dite_eq_left hb]
          exact hq.2
        | cast s =>
          exact hb_iff.mp hb s
  have hW_eq : planePrefixWeight p (r + 1) hr1 (W j) U F f' u =
      Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => g (eL.symm (j, u)) idx (ω idx)) := by
    have h1 : planePrefixWeight p (r + 1) hr1 (W j) U F f' u =
        Finset.sum Tr1 (fun b1 => planeFiberMass p (r + 1) hr1 (W j) U (planePrefixProj p (r + 1) hr1 u - b1)) := by
      unfold planePrefixWeight
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ Tr1)]
      · apply Finset.sum_congr rfl
        intro b1 hb1
        simp only [Tr1, Finset.mem_filter, Finset.mem_univ, true_and] at hb1
        rw [Set.indicator_of_mem hb1]
      · intro b1 hb1 hnot
        simp only [Tr1, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [Set.indicator_of_notMem hnot]
    rw [h1]
    have h2 : Finset.sum (Finset.univ : Finset (Fin m)) (fun idx => g (eL.symm (j, u)) idx (ω idx)) =
        Finset.sum ((Finset.univ : Finset (Fin m)) ×ˢ Fr) (fun (iq : Prod (Fin m) P) =>
          planeFiberMass p (r + 1) hr1 (W j) U (Fin.snoc (planePrefixProj p r hr u - (eT iq.1).val) (u ⟨r, hr1⟩ - eP (ω iq.1) - iq.2))) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro idx hidx
      dsimp only [g]
      rw [Equiv.apply_symm_apply]
    rw [h2]
    apply Finset.sum_bij
      (fun (b1 : Ar1) (hb1 : b1 ∈ Tr1) =>
        let hb := ((hmem_Tr1 b1).mp hb1).1
        (eT.symm ⟨fun t => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, hb⟩,
         b1 (Fin.last r) - eP (ω (eT.symm ⟨fun t => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, hb⟩))))
    · intro b1 hb1
      rw [Finset.mem_product]
      exact ⟨Finset.mem_univ (eT.symm ⟨fun t => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ((hmem_Tr1 b1).mp hb1).1⟩), ((hmem_Tr1 b1).mp hb1).2⟩
    · intro b1 hb1 b2 hb2 heq
      have hfst : eT.symm ⟨fun t => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ((hmem_Tr1 b1).mp hb1).1⟩ =
                  eT.symm ⟨fun t => b2 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ((hmem_Tr1 b2).mp hb2).1⟩ :=
        (Prod.mk.inj heq).1
      have hsnd : b1 (Fin.last r) - eP (ω (eT.symm ⟨fun t => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ((hmem_Tr1 b1).mp hb1).1⟩)) =
                  b2 (Fin.last r) - eP (ω (eT.symm ⟨fun t => b2 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ((hmem_Tr1 b2).mp hb2).1⟩)) :=
        (Prod.mk.inj heq).2
      have hinit : (fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) =
                   (fun (t : Fin r) => b2 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) :=
        congrArg Subtype.val (eT.symm.injective hfst)
      rw [hfst] at hsnd
      have hlast : b1 (Fin.last r) = b2 (Fin.last r) := sub_left_inj.mp hsnd
      funext i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast s => exact congrFun hinit s
    · intro iq hiq
      rw [Finset.mem_product] at hiq
      let b : Ar := (eT iq.1).val
      let b1 : Ar1 := Fin.snoc b (eP (ω iq.1) + iq.2)
      have hb1_init : (fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) = b := by
        funext t
        change Fin.snoc (α := fun (i : Fin (r + 1)) => P) b (eP (ω iq.1) + iq.2) t.castSucc = b t
        simp only [Fin.snoc_castSucc]
      have hb1_last : b1 (Fin.last r) = eP (ω iq.1) + iq.2 := by
        simp only [b1, Fin.snoc_last]
      have hb1_mem : b1 ∈ Tr1 := by
        rw [hmem_Tr1]
        have hbTr : (fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) ∈ Tr := by
          rw [hb1_init]; exact (eT iq.1).property
        use hbTr
        have hidx : eT.symm ⟨fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, hbTr⟩ = iq.1 := by
          apply eT.injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          exact hb1_init
        rw [hidx, hb1_last, add_sub_cancel_left]
        exact hiq.2
      use b1, hb1_mem
      have hidx : eT.symm ⟨fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ((hmem_Tr1 b1).mp hb1_mem).1⟩ = iq.1 := by
        apply eT.injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        exact hb1_init
      apply Prod.ext
      · exact hidx
      · dsimp only
        rw [hidx, hb1_last, add_sub_cancel_left]
    · intro b1 hb1
      congr 1
      let hb := ((hmem_Tr1 b1).mp hb1).1
      let idx := eT.symm ⟨fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, hb⟩
      have heT_idx : (eT idx).val = fun (t : Fin r) => b1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ := by
        dsimp only [idx]
        rw [Equiv.apply_symm_apply]
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        symm
        rw [sub_sub, add_sub_cancel]
        rfl
      | cast s =>
        simp only [Fin.snoc_castSucc]
        rw [heT_idx]
        rfl
  rw [hW_eq]
  have hlt := hω (eL.symm (j, u))
  have hz_eq : z = (Real.exp (1 : ℝ) ^ 2 * C * A) * (p : ℝ) ^ (15 - r) := by
    dsimp only [z, μ]; ring
  rw [← hz_eq]
  exact le_of_lt hlt

/-- Iterating the single-plane prefix-translation peeling step from r = 5 to r = 13 produces prefix
translations f whose 13-plane prefix weight is at most 2 e^16 C^14 p^3 uniformly over all weights
W_j and shifts u. -/
theorem planePrefix_peel_to_13 :
    ∀ (p : ℕ), Nat.Prime p → (10 : ℕ) ≤ p → ∀ (C : ℝ), (1 : ℝ) ≤ C → (1 : ℝ) ≤ Real.log (p : ℝ) →
      (10 : ℝ) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) ≤ (p : ℝ) →
      (625 : ℝ) * ((Real.log (p : ℝ)) ^ (9 : ℕ)) ≤ (p : ℝ) ^ (3 : ℕ) →
      ∀ (k : ℕ), (k : ℝ) ≤ (Real.log (p : ℝ)) ^ (6 : ℕ) → ∀ (W : Fin k → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (j : Fin k), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ W j x ∧ W j x ≤ C) ∧ finsum (W j) ≤ C * ((p : ℝ) ^ (16 : ℕ))) →
      ∀ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), (∀ (j : Fin k), planeFiberVar p (5 : ℕ) (Nat.le_add_right (5 : ℕ)
      (11 : ℕ)) (W j) U ≤ (10 : ℝ) * (C ^ (2 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^
      (16 : ℕ)) ∧ ∀ (s : ℕ), (6 : ℕ) ≤ s → s ≤ (12 : ℕ) →
      ∀ (hs : s ≤ (16 : ℕ)), planeNoncollinearTripleMass p s hs (W j) U ≤
      (10 : ℝ) * (C ^ (3 : ℕ)) * ((Real.log (p : ℝ)) ^ (6 : ℕ)) * ((p : ℝ) ^ (48 - 4 * s))) →
      ∀ (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), (Set.ncard (F i) : ℝ) ≤
      C * (p : ℝ)) → ∃ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), ∀ (j : Fin k), ∀ (u : Fin 16 →
      Prod (ZMod p) (ZMod p)), planePrefixWeight p (13 : ℕ) (Nat.le_add_right (13 : ℕ) (3 : ℕ))
      (W j) U F f u ≤ (2 : ℝ) * (Real.exp (1 : ℝ) ^ (16 : ℕ)) * (C ^ (14 : ℕ)) * ((p : ℝ) ^ (3 : ℕ)) :=
      by
  intro p hp hp10 C hC hlog hlog6 hlog9 k hk W hW U hU F hFcard
  have hbase : ∃ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)),
      ∀ (j : Fin k) (u : Fin 16 → Prod (ZMod p) (ZMod p)),
        planePrefixWeight p 5 (Nat.le_add_right 5 11) (W j) U F f u ≤ (2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ 0) * (p : ℝ) ^ (16 - 5) := by
    use fun i₀ b => Prod.mk (0 : ZMod p) (0 : ZMod p)
    intro j u
    have h5 := planePrefix5_weight_le p hp C hC hlog6 (W j) (fun x => ((hW j).1 x).1) (hW j).2 U (hU j).1 F hFcard
      (fun i₀ b => Prod.mk (0 : ZMod p) (0 : ZMod p)) (fun i₀ b => rfl) u
    simpa only [pow_zero, mul_one] using h5
  have hind : ∀ (d : ℕ) (hd : d ≤ 8),
      ∃ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)),
        ∀ (j : Fin k) (u : Fin 16 → Prod (ZMod p) (ZMod p)),
          planePrefixWeight p (5 + d) (by omega) (W j) U F f u ≤
          (2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ d) * (p : ℝ) ^ (16 - (5 + d)) := by
    intro d
    induction d with
    | zero =>
      intro hd0
      exact hbase
    | succ d ih =>
      intro hd8
      obtain ⟨f, hf⟩ := ih (by omega)
      have hA_ge : 2 * C ^ 6 ≤ 2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ d := by
        have h1 : (1 : ℝ) ≤ Real.exp (1 : ℝ) ^ 2 * C := by
          have he : (1 : ℝ) ≤ Real.exp (1 : ℝ) := Real.one_le_exp zero_le_one
          nlinarith
        have hpow : (1 : ℝ) ≤ (Real.exp (1 : ℝ) ^ 2 * C) ^ d := one_le_pow₀ h1
        have hnn : (0 : ℝ) ≤ 2 * C ^ 6 := by positivity
        nlinarith
      obtain ⟨f', hf'⟩ := planePrefix_peel_step p hp hp10 C hC hlog hlog6 hlog9 k hk W hW U hU F hFcard
        (5 + d) (by omega) (by omega) (by omega) (by omega)
        (2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ d) hA_ge f hf
      use f'
      intro j u
      have hstep := hf' j u
      have hcoeff : Real.exp (1 : ℝ) ^ 2 * C * (2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ d) =
          2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ (d + 1) := by
        rw [pow_succ]; ring
      have hexp : 15 - (5 + d) = 16 - (5 + (d + 1)) := by omega
      rw [hcoeff, hexp] at hstep
      exact hstep
  obtain ⟨f, hf⟩ := hind 8 (le_refl 8)
  use f
  intro j u
  have h13 := hf j u
  have hcoeff : 2 * C ^ 6 * (Real.exp (1 : ℝ) ^ 2 * C) ^ 8 = 2 * Real.exp (1 : ℝ) ^ 16 * C ^ 14 := by ring
  rw [hcoeff] at h13
  exact h13

/-- Weighted projection and prefix-dependent translation lemma on (Fin 16 → (ZMod p)²): for every C
≥ 1 there exist p₀ and C' > 0 such that for any prime p ≥ p₀, 16 plane sets F_i of size ≤ C p
meeting every affine line in ≤ C points, and at most (log p)^6 weights W_j ∈ [0, C] of total mass ≤
C p^16, some linear automorphism U and prefix translations f yield a twisted product set S(U, f)
whose convolution against every W_j and every shift v is at most C' (log p)^3. -/
theorem weighted_projection_prefix_translation :
    ∀ (C : ℝ), (1 : ℝ) ≤ C → ∃ (p₀ : ℕ), ∃ (C' : ℝ), (0 : ℝ) < C' ∧ ∀ (p : ℕ), Nat.Prime p → p₀ ≤ p →
      ∀ (F : Fin 16 → Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), (Set.ncard (F i) : ℝ) ≤
      C * (p : ℝ)) → (∀ (i : Fin 16), ∀ (α : ZMod p), ∀ (β : ZMod p),
      ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p)) →
      (Set.ncard (Set.ofPred (fun (q : Prod (ZMod p) (ZMod p)) => α * Prod.fst q + β * Prod.snd q = γ ∧
      q ∈ F i)) : ℝ) ≤ C) → ∀ (k : ℕ), (k : ℝ) ≤ (Real.log (p : ℝ)) ^ (6 : ℕ) → ∀ (W : Fin k → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → ℝ), (∀ (j : Fin k), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ W j x ∧ W j x ≤ C) ∧ finsum (W j) ≤ C * ((p : ℝ) ^ (16 : ℕ))) →
      ∃ (U : LinearEquiv (RingHom.id (ZMod p)) (Fin 16 → Prod (ZMod p) (ZMod p)) (Fin 16 →
      Prod (ZMod p) (ZMod p))), ∃ (f : ∀ (i₀ : Fin 16), (Fin (Fin.val i₀) → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), ∀ (j : Fin k), ∀ (v : Fin 16 →
      Prod (ZMod p) (ZMod p)), finsum (Set.indicator (Set.ofPred (fun (x : Fin 16 →
      Prod (ZMod p) (ZMod p)) => ∀ (i : Fin 16), (U x) i - f i (fun (t : Fin (Fin.val i)) =>
      (U x) (Fin.mk (Fin.val t) (Nat.lt_trans (Fin.isLt t) (Fin.isLt i)))) ∈ F i)) (fun (x : Fin 16 →
      Prod (ZMod p) (ZMod p)) => W j (v - x))) ≤ C' * ((Real.log (p : ℝ)) ^ (3 : ℕ)) := by
  intro C hC
  obtain ⟨p₀, hp₀10, hthresh⟩ := exists_prime_log_threshold C hC
  let C' : ℝ := 35 * (C ^ 2 + C + 1) + 2 * Real.exp (1 : ℝ) ^ 18 * C ^ 17
  have hC'_pos : (0 : ℝ) < C' := by positivity
  use p₀, C'
  constructor
  · exact hC'_pos
  · intro p hp hpp₀ F hFcard hFline k hk W hW
    have hp10 : 10 ≤ p := le_trans hp₀10 hpp₀
    obtain ⟨hlog, hlog6, hlog9, hC3⟩ := hthresh p hpp₀
    obtain ⟨U, hU⟩ := exists_good_linearEquiv p hp C hC hlog hC3 k hk W hW
    obtain ⟨f13, hf13⟩ := planePrefix_peel_to_13 p hp hp10 C hC hlog hlog6 hlog9 k hk W hW U
      (fun j => ⟨(hU j).1, (hU j).2.1⟩) F hFcard
    obtain ⟨f, hf⟩ := planePrefix_peel_final_three p hp hp10 C hC hlog hlog6 k hk W
      (fun j => (hW j).1) U (fun j => (hU j).2.2) F hFcard hFline f13 hf13
    exact ⟨U, f, hf⟩

end Erdos66
