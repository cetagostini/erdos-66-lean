module

public import Erdos66.Arithmetic.Parameters
public import Erdos66.Coloring.SymmetricPairs
public import Erdos66.Planes.Classes

/-! # Controlling label collisions in each of the sixteen planes -/

@[expose] public section

namespace Erdos66

/-- Given private primes q_s dividing t + s and not dividing t + s' for s ≠ s', all off-diagonal
slope ratios (t + s₂)/(t + s₁) with s₁ ≠ s₂ are globally pairwise distinct. -/
theorem planeRatio_global_distinct :
    ∀ (m : ℕ), 2 ≤ m → ∀ (t : ℕ), 1 ≤ t → ∀ (q : Fin m → ℕ), (∀ (s : Fin m), Nat.Prime (q s)) →
      (∀ (s : Fin m), (t + Fin.val s) % q s = 0) → (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' →
      (t + Fin.val s') % q s ≠ 0) → ∀ (s₁ : Fin m), ∀ (s₂ : Fin m), ∀ (s₁' : Fin m),
      ∀ (s₂' : Fin m), s₁ ≠ s₂ → s₁' ≠ s₂' → (t + Fin.val s₂) * (t + Fin.val s₁') =
      (t + Fin.val s₂') * (t + Fin.val s₁) → s₁ = s₁' ∧ s₂ = s₂' := by
  intro m hm t ht q hq_pr hq_div hq_ndiv s₁ s₂ s₁' s₂' hne hne' heq
  -- Private prime q s₂ divides t + s₂, hence divides (t + s₂') * (t + s₁).
  have hdvd_lhs : q s₂ ∣ (t + s₂.val) * (t + s₁'.val) :=
    dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (hq_div s₂)) (t + s₁'.val)
  have hdvd_rhs : q s₂ ∣ (t + s₂'.val) * (t + s₁.val) := by
    rw [← heq]
    exact hdvd_lhs
  have hndvd_s1 : ¬ (q s₂ ∣ t + s₁.val) := fun h => hq_ndiv s₂ s₁ hne.symm (Nat.mod_eq_zero_of_dvd h)
  have hdvd_s2' : q s₂ ∣ t + s₂'.val := ((hq_pr s₂).dvd_mul.mp hdvd_rhs).resolve_right hndvd_s1
  -- Only t + s₂ is divisible by q s₂, forcing s₂ = s₂'.
  have hs2 : s₂ = s₂' := by
    by_contra hne2
    exact hq_ndiv s₂ s₂' hne2 (Nat.mod_eq_zero_of_dvd hdvd_s2')
  subst hs2
  have hpos : 0 < t + s₂.val := by omega
  have hval : t + s₁'.val = t + s₁.val := Nat.eq_of_mul_eq_mul_left hpos heq
  exact ⟨Fin.ext (by omega), rfl⟩

/-- Over ZMod p for an odd prime p, the cross-ratio (u_{t'} u_{s₀}) / (u_s u_{t₀}) of four nonzero
residues with prescribed ±1 Jacobi symbols is a square in ZMod p if and only if the products of the
corresponding signs agree. -/
theorem zmod_ratio_isSquare_iff_signs :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (us : ZMod p), ∀ (ut' : ZMod p), ∀ (us₀ : ZMod p),
      ∀ (ut₀ : ZMod p), us ≠ (0 : ZMod p) → ut' ≠ (0 : ZMod p) → us₀ ≠ (0 : ZMod p) →
      ut₀ ≠ (0 : ZMod p) → ∀ (es : ℤ), ∀ (et' : ℤ), ∀ (es₀ : ℤ), ∀ (et₀ : ℤ), (es = (1 : ℤ) ∨
      es = -(1 : ℤ)) → (et' = (1 : ℤ) ∨ et' = -(1 : ℤ)) → (es₀ = (1 : ℤ) ∨ es₀ = -(1 : ℤ)) →
      (et₀ = (1 : ℤ) ∨ et₀ = -(1 : ℤ)) → jacobiSym (ZMod.val us : ℤ) p = es →
      jacobiSym (ZMod.val ut' : ℤ) p = et' → jacobiSym (ZMod.val us₀ : ℤ) p = es₀ →
      jacobiSym (ZMod.val ut₀ : ℤ) p = et₀ → ((∃ (w : ZMod p), w ^ 2 =
      (ut' * us₀) * ZMod.inv p (us * ut₀)) ↔ es * et' = es₀ * et₀) := by
  intro p hp hp2 us ut' us₀ ut₀ hus hut' hus₀ hut₀ es et' es₀ et₀ hes het' hes₀ het₀ hjs hjt' hjs₀ hjt₀
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hjac_mul : ∀ x y : ZMod p, jacobiSym (ZMod.val (x * y) : ℤ) p = jacobiSym (ZMod.val x : ℤ) p * jacobiSym (ZMod.val y : ℤ) p := by
    intro x y
    have hv : (ZMod.val (x * y) : ℤ) = ((ZMod.val x : ℤ) * (ZMod.val y : ℤ)) % (p : ℤ) := by
      rw [ZMod.val_mul, Int.natCast_emod, Int.natCast_mul]
    rw [hv, ← jacobiSym.mod_left ((ZMod.val x : ℤ) * (ZMod.val y : ℤ)) p, jacobiSym.mul_left]
  set d : ZMod p := (ut' * us₀) * ZMod.inv p (us * ut₀) with hd_def
  have hjac_d : jacobiSym (ZMod.val d : ℤ) p = (es * et') * (es₀ * et₀) := by
    have h1 := zmod_jacobi_mul_inv_eq p hp (us * ut₀) (ut' * us₀) (1 : ZMod p) (mul_ne_zero hus hut₀)
    have h1eq : (ut' * us₀) * ZMod.inv p (us * ut₀) * (1 : ZMod p) = d := by rw [mul_one, hd_def]
    rw [h1eq] at h1
    have hv1 : (ZMod.val (1 : ZMod p) : ℤ) = 1 := by rw [ZMod.val_one]; rfl
    rw [h1, hv1, jacobiSym.one_left, mul_one, hjac_mul us ut₀, hjac_mul ut' us₀, hjs, hjt₀, hjt', hjs₀]
    ring
  have hcard := zmod_square_root_ncard_eq_jacobi p hp hp2 d
  rw [hjac_d] at hcard
  have hiff : (∃ w : ZMod p, w ^ 2 = d) ↔ 0 < Set.ncard (Set.ofPred (fun t : ZMod p => t ^ 2 = d)) :=
    (Set.ncard_pos (Set.toFinite (Set.ofPred (fun t : ZMod p => t ^ 2 = d)))).symm
  rw [hiff]
  rcases hes with rfl | rfl <;> rcases het' with rfl | rfl <;> rcases hes₀ with rfl | rfl <;> rcases het₀ with rfl | rfl <;> omega

/-- For a single parabola plane with private-prime slopes t + s, ±1 sign vector ε, and squarefree
multiplicatively independent generators n representing all sign-compatible slope ratios with
denominator M_den = (∏_r (t + r))², applying mqColor_exists to the positive-product and
negative-product off-diagonal ratio lists yields a single product coloring C : ZMod p → Fin M with 1
≤ M ≤ C_col * p^(2 / k²) separating all but fewer than k off-diagonal pairs of each sign class for
every center t_ctr and nonzero scale Δ_scaled. -/
theorem singlePlane_twoList_color_exists :
    ∀ (m : ℕ), 2 ≤ m → ∀ (k : ℕ), 1 ≤ k → ∀ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨
      ε s = -(1 : ℤ)) → ∀ (t : ℕ), 1 ≤ t → ∀ (q : Fin m → ℕ), (∀ (s : Fin m), Nat.Prime (q s)) →
      (∀ (s : Fin m), (t + Fin.val s) % q s = 0) → (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' →
      (t + Fin.val s') % q s ≠ 0) → ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (j : Fin b), 2 ≤ n j) →
      (∀ (S : Finset (Fin b)), (∃ (j : Fin b), j ∈ S) → ∀ (r : ℕ), Finset.prod S n ≠ r ^ (2 : ℕ)) →
      (∀ (s : Fin m), ∀ (t' : Fin m), ∀ (s₀ : Fin m), ∀ (t₀ : Fin m), ε s * ε t' = ε s₀ * ε t₀ →
      ∃ (c : ℕ), ∃ (I : Finset (Fin b)), 1 ≤ c ∧ c ^ (2 : ℕ) * ((t + Fin.val s) * (t + Fin.val t₀)) *
      Finset.prod I n = ((Finset.prod (Finset.univ : Finset (Fin m)) (fun (r : Fin m) =>
      t + Fin.val r)) ^ (2 : ℕ)) ^ (2 : ℕ) * ((t + Fin.val t') * (t + Fin.val s₀))) → ∃ (C_col : ℝ),
      ∃ (p₀ : ℕ), (0 : ℝ) < C_col ∧ 3 * m ^ (7 : ℕ) ≤ p₀ ∧ 2 * (t + m) + 1 ≤ p₀ ∧
      ∀ (p : ℕ), Nat.Prime p → p₀ ≤ p → (∀ (j : Fin b), ∃ (r : ZMod p), r ^ (2 : ℕ) = (n j : ZMod p)) →
      ∃ (M : ℕ), ∃ (C : ZMod p → Fin M), 1 ≤ M ∧ (M : ℝ) ≤
      C_col * Real.rpow (p : ℝ) ((2 : ℝ) / ((k ^ (2 : ℕ) : ℕ) : ℝ)) ∧ ∀ (σ : ℤ), (σ = (1 : ℤ) ∨
      σ = -(1 : ℤ)) → ∀ (t_ctr : ZMod p), ∀ (Δ_scaled : ZMod p), Δ_scaled ≠ (0 : ZMod p) →
      Set.ncard (Set.ofPred (fun (st : Prod (Fin m) (Fin m)) => Prod.fst st ≠ Prod.snd st ∧
      ε (Prod.fst st) * ε (Prod.snd st) = σ ∧ ∃ (δ_s : ZMod p), δ_s ^ (2 : ℕ) =
      ((t + Fin.val (Prod.snd st) : ℕ) : ZMod p) * ZMod.inv p ((t + Fin.val
      (Prod.fst st) : ℕ) : ZMod p) * Δ_scaled ∧ C (t_ctr + δ_s) = C (t_ctr - δ_s))) < k := by
  intro m hm k hk ε hε t ht q hq_pr hq_div hq_ndiv b n hn_ge2 hn_nsq hratio
  set M_den : ℕ := (Finset.univ.prod fun r : Fin m => t + r.val) ^ 2
  have hM_den_pos : 1 ≤ M_den := pow_pos (Finset.prod_pos fun (r : Fin m) _ => Nat.add_pos_left ht r.val) 2
  have hn_pos : ∀ j, 1 ≤ n j := fun j => le_trans (by omega) (hn_ge2 j)
  -- Translate Finset non-squareness to mqSubprod over Boolean masks.
  have hn_mq : ∀ I, (∃ i, I i = true) → ¬∃ r, r ^ 2 = mqSubprod b n I := by
    rintro I ⟨i0, hi0⟩ ⟨r, hr⟩
    set S := Finset.univ.filter fun j : Fin b => I j = true
    have hprod_eq : mqSubprod b n I = S.prod n := by
      unfold mqSubprod
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => I j = true)]
      have h1 : S.prod (fun j => cond (I j) (n j) 1) = S.prod n :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl
      have h2 : (Finset.univ.filter fun j => ¬ I j = true).prod (fun j => cond (I j) (n j) 1) = 1 :=
        Finset.prod_eq_one fun j hj => by rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2]; rfl
      rw [h1, h2, mul_one]
    exact hn_nsq S ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩ r (hprod_eq.symm.trans hr.symm)
  -- Build a coloring for one sign class σ ∈ {1, -1} via mqColor_exists.
  have hsingle : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∃ C_s p_s, (0 : ℝ) < C_s ∧
      ∀ p, Nat.Prime p → p_s ≤ p → 2 * (t + m) + 1 ≤ p → M_den + 1 ≤ p →
        ∀ r : Fin b → ZMod p, (∀ j, r j ^ 2 = n j) →
        ∃ M_s, ∃ C_f : ZMod p → Fin M_s, 1 ≤ M_s ∧ (M_s : ℝ) ≤ C_s * (p : ℝ) ^ ((1 : ℝ) / ((k ^ 2 : ℕ) : ℝ)) ∧
          ∀ t_ctr Δ, Δ ≠ 0 → Set.ncard (Set.ofPred fun st : Fin m × Fin m =>
            st.1 ≠ st.2 ∧ ε st.1 * ε st.2 = σ ∧
            ∃ δ_s, δ_s ^ 2 = ((t + st.2.val : ℕ) : ZMod p) * ZMod.inv p ((t + st.1.val : ℕ) : ZMod p) * Δ ∧
              C_f (t_ctr + δ_s) = C_f (t_ctr - δ_s)) < k := by
    intro σ hσ
    set I_σ := Finset.univ.filter fun st : Fin m × Fin m => st.1 ≠ st.2 ∧ ε st.1 * ε st.2 = σ
    by_cases hne : I_σ.Nonempty
    · rcases hne with ⟨⟨s₀, t₀⟩, href⟩
      have href_sign : ε s₀ * ε t₀ = σ := (Finset.mem_filter.mp href).2.2
      set sz := I_σ.card
      let eI : {st : Fin m × Fin m // st ∈ I_σ} ≃ Fin sz := Fintype.equivFinOfCardEq (Fintype.card_coe I_σ)
      have hch : ∀ idx : Fin sz, ∃ (c : ℕ) (I : Finset (Fin b)), 1 ≤ c ∧
          c ^ 2 * ((t + (eI.symm idx).val.1.val) * (t + t₀.val)) * I.prod n =
          M_den ^ 2 * ((t + (eI.symm idx).val.2.val) * (t + s₀.val)) := fun idx =>
        hratio _ _ s₀ t₀ ((Finset.mem_filter.mp (eI.symm idx).property).2.2.trans href_sign.symm)
      let c_fn := fun idx => Classical.choose (hch idx)
      let I_fn := fun idx => Classical.choose (Classical.choose_spec (hch idx))
      have hci : ∀ idx, 1 ≤ c_fn idx ∧ c_fn idx ^ 2 * ((t + (eI.symm idx).val.1.val) * (t + t₀.val)) * (I_fn idx).prod n =
          M_den ^ 2 * ((t + (eI.symm idx).val.2.val) * (t + s₀.val)) := fun idx =>
        Classical.choose_spec (Classical.choose_spec (hch idx))
      let q_list := fun idx => c_fn idx ^ 2 * (I_fn idx).prod n
      have hq_pos : ∀ idx, 1 ≤ q_list idx := fun idx =>
        Nat.mul_pos (pow_pos (hci idx).1 2) (Finset.prod_pos fun j _ => hn_pos j)
      have hq_eq : ∀ idx, q_list idx * ((t + (eI.symm idx).val.1.val) * (t + t₀.val)) =
          M_den ^ 2 * ((t + (eI.symm idx).val.2.val) * (t + s₀.val)) := fun idx => by
        have := (hci idx).2; dsimp only [q_list]; linarith
      have hq_inj : Function.Injective q_list := by
        intro i1 i2 heq
        set st1 := (eI.symm i1).val; set st2 := (eI.symm i2).val
        have hmul : q_list i1 * ((t + st1.1.val) * (t + t₀.val)) * ((t + st2.1.val) * (t + t₀.val)) =
            q_list i2 * ((t + st2.1.val) * (t + t₀.val)) * ((t + st1.1.val) * (t + t₀.val)) := by rw [heq]; ring
        rw [hq_eq i1, hq_eq i2] at hmul
        have hcross : M_den ^ 2 * (t + s₀.val) * ((t + st1.2.val) * (t + st2.1.val)) =
            M_den ^ 2 * (t + s₀.val) * ((t + st2.2.val) * (t + st1.1.val)) :=
          Nat.eq_of_mul_eq_mul_right (by omega : 0 < t + t₀.val) (by linarith)
        have hpair := planeRatio_global_distinct m hm t ht q hq_pr hq_div hq_ndiv st1.1 st1.2 st2.1 st2.2
          (Finset.mem_filter.mp (eI.symm i1).property).2.1 (Finset.mem_filter.mp (eI.symm i2).property).2.1
          (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hM_den_pos 2) (by omega)) hcross)
        exact eI.symm.injective (Subtype.ext (Prod.ext hpair.1 hpair.2))
      let mask : Fin sz → Fin b → Bool := fun idx j => decide (j ∈ I_fn idx)
      let eB : Fin sz → (Fin b → Bool) → ℤ := fun idx K => if K = mask idx then 1 else 0
      let α_list : Fin sz → (Fin b → Bool) → ℤ := fun idx K => (c_fn idx : ℤ) * eB idx K
      have hα_sq : ∀ idx, mqMul b n (α_list idx) (α_list idx) (mqEmpty b) = q_list idx ∧
          ∀ K, K ≠ mqEmpty b → mqMul b n (α_list idx) (α_list idx) K = 0 := by
        intro idx; have hl := mqMul_ring_laws b n
        have hsc : ∀ K, mqMul b n (α_list idx) (α_list idx) K = (c_fn idx : ℤ) * ((c_fn idx : ℤ) * mqMul b n (eB idx) (eB idx) K) := fun K => by
          rw [congrFun (hl.2.2.2.2.2.2.1 _ _ _) K, congrFun (hl.2.1 _ _) K, congrFun (hl.2.2.2.2.2.2.1 _ _ _) K]
        have hb := hl.2.2.2.2.2.2.2 (mask idx) (mask idx) (eB idx) ⟨by simp [eB], fun K hK => by simp [eB, hK]⟩
          (eB idx) ⟨by simp [eB], fun K hK => by simp [eB, hK]⟩
        have hxor : mqXor b (mask idx) (mask idx) = mqEmpty b := funext fun j => by simp [mqXor, mqEmpty]
        have hw : mqWeight b n (mask idx) (mask idx) = (((I_fn idx).prod n : ℕ) : ℤ) := by
          unfold mqWeight
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ I_fn idx)]
          have hf1 : (Finset.univ.filter fun j => j ∈ I_fn idx) = I_fn idx := by ext; simp
          have hp1 : (Finset.univ.filter fun j => j ∈ I_fn idx).prod (fun j => cond (Bool.and (mask idx j) (mask idx j)) (n j : ℤ) 1) = (((I_fn idx).prod n : ℕ) : ℤ) := by
            rw [hf1, Nat.cast_prod]; exact Finset.prod_congr rfl fun j hj => by simp [mask, hj]
          have hp2 : (Finset.univ.filter fun j => ¬ j ∈ I_fn idx).prod (fun j => cond (Bool.and (mask idx j) (mask idx j)) (n j : ℤ) 1) = 1 :=
            Finset.prod_eq_one fun j hj => by simp [mask, (Finset.mem_filter.mp hj).2]
          rw [hp1, hp2, mul_one]
        exact ⟨by rw [hsc _, (hb _).1 hxor.symm, hw]; dsimp only [q_list]; push_cast; ring,
          fun K hK => by rw [hsc K, (hb K).2 (by rw [hxor]; exact hK), mul_zero, mul_zero]⟩
      rcases mqColor_exists b n hn_pos hn_mq k hk sz α_list M_den hM_den_pos q_list hq_pos hq_inj hα_sq with
        ⟨C_s, p_s, hCs_pos, hcol⟩
      refine ⟨C_s, p_s, hCs_pos, fun p hp hp_ge h2tm hMp r hr => ?_⟩
      have hpFact : Fact (Nat.Prime p) := Fact.mk hp
      have hne0 : NeZero p := ⟨hp.ne_zero⟩
      rcases hcol p hp hp_ge r hr with ⟨M_s, C_f, hMs_pos, hMs_bd, hsep⟩
      refine ⟨M_s, C_f, hMs_pos, hMs_bd, fun t_ctr Δ hΔ => ?_⟩
      classical
      let u : Fin m → ZMod p := fun s => ((t + s.val : ℕ) : ZMod p)
      set F := Finset.univ.filter fun st : Fin m × Fin m =>
        st.1 ≠ st.2 ∧ ε st.1 * ε st.2 = σ ∧ ∃ δ_s, δ_s ^ 2 = u st.2 * ZMod.inv p (u st.1) * Δ ∧ C_f (t_ctr + δ_s) = C_f (t_ctr - δ_s)
      have hFn : Set.ncard (Set.ofPred fun st : Fin m × Fin m => st.1 ≠ st.2 ∧ ε st.1 * ε st.2 = σ ∧
          ∃ δ_s, δ_s ^ 2 = u st.2 * ZMod.inv p (u st.1) * Δ ∧ C_f (t_ctr + δ_s) = C_f (t_ctr - δ_s)) = F.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp [F]
      rw [hFn]
      by_cases hFne : F.Nonempty
      · rcases hFne with ⟨st1, hst1⟩
        have hst1p := (Finset.mem_filter.mp hst1).2
        rcases hst1p.2.2 with ⟨δ1, hδ1_sq, hδ1_col⟩
        have hu_nz : ∀ s, u s ≠ 0 := fun s h0 =>
          Nat.not_dvd_of_pos_of_lt (by omega) (by have := s.isLt; omega) ((ZMod.natCast_eq_zero_iff (t + s.val) p).mp h0)
        have hM_nz : (M_den : ZMod p) ≠ 0 := fun h0 =>
          Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff M_den p).mp h0)
        have hhom := mqReduce_hom_and_norm_dvd b n p hp r hr
        let ρ : Fin sz → ZMod p := fun idx => mqReduce b p r (α_list idx) * ZMod.inv p (M_den : ZMod p)
        have hρ_sq : ∀ idx, ρ idx ^ 2 = (u (eI.symm idx).val.2 * u s₀) * ZMod.inv p (u (eI.symm idx).val.1 * u t₀) := fun idx => by
          have hm1 : mqMul b n (α_list idx) (α_list idx) = fun K => (q_list idx : ℤ) * mqOne b K := funext fun K => by
            have h1 := (mqMul_ring_laws b n).1
            by_cases hK : K = mqEmpty b
            · subst hK; rw [(hα_sq idx).1, h1.1, mul_one]
            · rw [(hα_sq idx).2 K hK, h1.2 K hK, mul_zero]
          have hred : mqReduce b p r (α_list idx) ^ 2 = q_list idx := by
            rw [sq, ← hhom.2.2.2.1 _ _, hm1, hhom.2.2.1, hhom.1, mul_one, Int.cast_natCast]
          have hc : (q_list idx : ZMod p) * (u (eI.symm idx).val.1 * u t₀) =
              (M_den : ZMod p) ^ 2 * (u (eI.symm idx).val.2 * u s₀) := by
            simpa only [u, Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast (R := ZMod p)) (hq_eq idx)
          have h1 := hu_nz (eI.symm idx).val.1; have h2 := hu_nz t₀
          dsimp only [ρ]; rw [mul_pow, hred]
          change (q_list idx : ZMod p) * (M_den : ZMod p)⁻¹ ^ 2 = (u _ * u s₀) * (u _ * u t₀)⁻¹
          field_simp [hM_nz, h1, h2]; linear_combination hc
        have hρ_nz : ∀ idx, ρ idx ≠ 0 := fun idx h0 => by
          have hsq := hρ_sq idx; rw [h0, zero_pow (by omega)] at hsq
          exact mul_ne_zero (mul_ne_zero (hu_nz _) (hu_nz s₀)) (inv_ne_zero (mul_ne_zero (hu_nz _) (hu_nz t₀))) hsq.symm
        have hst1m : st1 ∈ I_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst1p.1, hst1p.2.1⟩
        set idx1 := eI ⟨st1, hst1m⟩
        have hδ1_nz : δ1 ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by omega)] at hδ1_sq
          exact mul_ne_zero (mul_ne_zero (hu_nz st1.2) (inv_ne_zero (hu_nz st1.1))) hΔ hδ1_sq.symm
        set z₀ := δ1 * ZMod.inv p (ρ idx1)
        have hz0 : z₀ ≠ 0 := mul_ne_zero hδ1_nz (inv_ne_zero (hρ_nz idx1))
        have hle : F.card ≤ (Finset.univ.filter fun idx => C_f (t_ctr + ρ idx * z₀) = C_f (t_ctr - ρ idx * z₀)).card := by
          apply Finset.card_le_card_of_injOn (fun st => if hm : st ∈ I_σ then eI ⟨st, hm⟩ else idx1)
          · intro st hst
            have hstp := (Finset.mem_filter.mp hst).2
            have hm' : st ∈ I_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstp.1, hstp.2.1⟩
            simp only [hm', dite_true]; set idx := eI ⟨st, hm'⟩
            rcases hstp.2.2 with ⟨δ_s, hδs_sq, hδs_col⟩
            have h1 := hρ_sq idx; rw [congrArg Subtype.val (eI.symm_apply_apply ⟨st, hm'⟩)] at h1
            have h2 := hρ_sq idx1; rw [congrArg Subtype.val (eI.symm_apply_apply ⟨st1, hst1m⟩)] at h2
            have hsq : (ρ idx * z₀) ^ 2 = δ_s ^ 2 := by
              have ha := hu_nz st.1; have hb := hu_nz st.2; have hc := hu_nz st1.1
              have hd := hu_nz st1.2; have he := hu_nz s₀; have hf := hu_nz t₀
              have hsq_gen : ∀ x y : ZMod p, (x * (δ1 * y⁻¹)) ^ 2 = x ^ 2 * (δ1 ^ 2 * (y ^ 2)⁻¹) := fun x y => by rw [mul_pow, mul_pow, inv_pow]
              change (ρ idx * (δ1 * (ρ idx1)⁻¹)) ^ 2 = δ_s ^ 2
              rw [hsq_gen (ρ idx) (ρ idx1), h1, h2, hδ1_sq, hδs_sq]
              change (u st.2 * u s₀ * (u st.1 * u t₀)⁻¹) *
                ((u st1.2 * (u st1.1)⁻¹ * Δ) * (u st1.2 * u s₀ * (u st1.1 * u t₀)⁻¹)⁻¹) = u st.2 * (u st.1)⁻¹ * Δ
              field_simp [ha, hb, hc, hd, he, hf]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp' | hn'
            · rw [hp']; exact hδs_col
            · rw [hn', sub_neg_eq_add, ← sub_eq_add_neg]; exact hδs_col.symm
          · intro a ha b' hb' heq
            have hma : a ∈ I_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp ha).2.2.1⟩
            have hmb : b' ∈ I_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb').2.1, (Finset.mem_filter.mp hb').2.2.1⟩
            simp only [hma, hmb, dite_true] at heq; exact congrArg Subtype.val (eI.injective heq)
        exact lt_of_le_of_lt hle (hsep t_ctr z₀ hz0)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; omega
    · refine ⟨1, 1, by norm_num, fun p hp _ _ _ _ _ => ⟨1, fun _ => ⟨0, by omega⟩, le_refl 1, ?_, fun _ Δ _ => ?_⟩⟩
      · simpa using Real.one_le_rpow (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p) (by positivity : (0 : ℝ) ≤ 1 / ((k ^ 2 : ℕ) : ℝ))
      · have hemp : Set.ofPred (fun st : Fin m × Fin m => st.1 ≠ st.2 ∧ ε st.1 * ε st.2 = σ ∧
            ∃ δ_s, δ_s ^ 2 = ((t + st.2.val : ℕ) : ZMod p) * ZMod.inv p ((t + st.1.val : ℕ) : ZMod p) * Δ ∧
              (⟨0, by omega⟩ : Fin 1) = ⟨0, by omega⟩) = ∅ := by
          ext st; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact hne ⟨st, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
        rw [hemp, Set.ncard_empty]; omega
  -- Combine the positive-product and negative-product colorings into C = (C⁺, C⁻).
  rcases hsingle 1 (Or.inl rfl) with ⟨C_pos, p_pos, hCp, hcol_p⟩
  rcases hsingle (-1) (Or.inr rfl) with ⟨C_neg, p_neg, hCn, hcol_n⟩
  refine ⟨C_pos * C_neg, max (max p_pos p_neg) (max (3 * m ^ 7) (max (2 * (t + m) + 1) (M_den + 1))),
    mul_pos hCp hCn, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _), fun p hp hp_ge hroots => ?_⟩
  have h1 : p_pos ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp_ge
  have h2 : p_neg ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp_ge
  have h3 : 2 * (t + m) + 1 ≤ p := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hp_ge
  have h4 : M_den + 1 ≤ p := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hp_ge
  rcases hcol_p p hp h1 h3 h4 (fun j => Classical.choose (hroots j)) (fun j => Classical.choose_spec (hroots j)) with
    ⟨Mp, Cp, hMp1, hMp_bd, hsep_p⟩
  rcases hcol_n p hp h2 h3 h4 (fun j => Classical.choose (hroots j)) (fun j => Classical.choose_spec (hroots j)) with
    ⟨Mn, Cn, hMn1, hMn_bd, hsep_n⟩
  let eP : Fin Mp × Fin Mn ≃ Fin (Mp * Mn) := finProdFinEquiv
  refine ⟨Mp * Mn, fun x => eP (Cp x, Cn x), Nat.mul_pos hMp1 hMn1, ?_, fun σ hσ t_ctr Δ hΔ => ?_⟩
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hmul := mul_le_mul hMp_bd hMn_bd (Nat.cast_nonneg _) (mul_nonneg hCp.le (Real.rpow_nonneg hp0.le _))
    rw [Nat.cast_mul]; refine le_trans hmul (le_of_eq ?_)
    have hadd : (1 : ℝ) / ((k ^ 2 : ℕ) : ℝ) + 1 / ((k ^ 2 : ℕ) : ℝ) = 2 / ((k ^ 2 : ℕ) : ℝ) := by ring
    calc C_pos * (p : ℝ) ^ ((1 : ℝ) / ((k ^ 2 : ℕ) : ℝ)) * (C_neg * (p : ℝ) ^ ((1 : ℝ) / ((k ^ 2 : ℕ) : ℝ)))
        = C_pos * C_neg * ((p : ℝ) ^ ((1 : ℝ) / ((k ^ 2 : ℕ) : ℝ)) * (p : ℝ) ^ ((1 : ℝ) / ((k ^ 2 : ℕ) : ℝ))) := by ring
      _ = C_pos * C_neg * (p : ℝ) ^ ((2 : ℝ) / ((k ^ 2 : ℕ) : ℝ)) := by rw [← Real.rpow_add hp0, hadd]
  · rcases hσ with rfl | rfl
    · refine lt_of_le_of_lt (Set.ncard_le_ncard (fun st hst => ?_) (Set.toFinite _)) (hsep_p t_ctr Δ hΔ)
      rcases hst with ⟨h1, h2, δ_s, hsq, hc⟩; exact ⟨h1, h2, δ_s, hsq, congrArg Prod.fst (eP.injective hc)⟩
    · refine lt_of_le_of_lt (Set.ncard_le_ncard (fun st hst => ?_) (Set.toFinite _)) (hsep_n t_ctr Δ hΔ)
      rcases hst with ⟨h1, h2, δ_s, hsq, hc⟩; exact ⟨h1, h2, δ_s, hsq, congrArg Prod.snd (eP.injective hc)⟩

/-- For a single parabola plane with private-prime slopes t + s, ±1 signs ε, and squarefree
multiplicatively independent generators n representing all sign-compatible slope ratios, proves
global pairwise distinctness of all off-diagonal ratios (t + s₂)/(t + s₁) and constructs a universal
two-list coloring C : ZMod p → Fin M with 1 ≤ M ≤ C_col * p^(2 / k²) such that for any
non-degenerate patch heights z and every (a, b₀, h), each fixed (s, s') with s + s' ≡ h (mod m) has
at most 6 representations and the total number of diagonal or label-colliding representations is at
most 4 * k + 12. -/
theorem singlePlane_collision_bound :
    ∀ (m : ℕ), 2 ≤ m → ∀ (k : ℕ), 1 ≤ k → ∀ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨
      ε s = -(1 : ℤ)) → ∀ (t : ℕ), 1 ≤ t → ∀ (q : Fin m → ℕ), (∀ (s : Fin m), Nat.Prime (q s)) →
      (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' → q s ≠ q s') → (∀ (s : Fin m), (t + Fin.val s) % q s = 0 ∧
      (t + Fin.val s) % (q s * q s) ≠ 0) → (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' →
      (t + Fin.val s') % q s ≠ 0) → ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (j : Fin b), 2 ≤ n j ∧
      (∀ (d : ℕ), 2 ≤ d → n j % (d * d) ≠ 0)) → (∀ (S : Finset (Fin b)), (∃ (j : Fin b), j ∈ S) →
      ∀ (r : ℕ), Finset.prod S n ≠ r ^ (2 : ℕ)) → (∀ (s : Fin m), ∀ (t' : Fin m), ∀ (s₀ : Fin m),
      ∀ (t₀ : Fin m), ε s * ε t' = ε s₀ * ε t₀ → ∃ (c : ℕ), ∃ (I : Finset (Fin b)), 1 ≤ c ∧
      c ^ (2 : ℕ) * ((t + Fin.val s) * (t + Fin.val t₀)) * Finset.prod I n =
      ((Finset.prod (Finset.univ : Finset (Fin m)) (fun (r : Fin m) =>
      t + Fin.val r)) ^ (2 : ℕ)) ^ (2 : ℕ) * ((t + Fin.val t') * (t + Fin.val s₀))) → (∀ (s₁ : Fin m),
      ∀ (s₂ : Fin m), ∀ (s₁' : Fin m), ∀ (s₂' : Fin m), s₁ ≠ s₂ → s₁' ≠ s₂' →
      (t + Fin.val s₂) * (t + Fin.val s₁') = (t + Fin.val s₂') * (t + Fin.val s₁) → s₁ = s₁' ∧
      s₂ = s₂') ∧ ∃ (C_col : ℝ), ∃ (p₀ : ℕ), (0 : ℝ) < C_col ∧ 3 * m ^ (7 : ℕ) ≤ p₀ ∧
      2 * (t + m) + 1 ≤ p₀ ∧ ∀ (p : ℕ), Nat.Prime p → p₀ ≤ p →
      (∀ (s : Fin m), jacobiSym (ZMod.val ((t + Fin.val s : ℕ) : ZMod p) : ℤ) p = ε s) → (∀ (j : Fin b),
      ∃ (r : ZMod p), r ^ (2 : ℕ) = (n j : ZMod p)) → ∃ (M : ℕ), ∃ (C : ZMod p → Fin M), 1 ≤ M ∧
      (M : ℝ) ≤ C_col * Real.rpow (p : ℝ) ((2 : ℝ) / ((k ^ (2 : ℕ) : ℕ) : ℝ)) ∧ ∀ (z : Fin m → Fin m →
      ZMod p), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m), ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ →
      (s₁ ≠ s₂ ∨ r₁ ≠ r₂) → patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) → (∀ (h : ZMod m),
      ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (r₁ : Fin m), ∀ (r₁' : Fin m), ∀ (s₂ : Fin m), ∀ (t₂ : Fin m),
      ∀ (r₂ : Fin m), ∀ (r₂' : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → r₁ ≠ s₁ → r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ →
      ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) → ¬ ((s₁ = s₂ ∧ r₁ = r₂) ∧ (t₁ = t₂ ∧
      r₁' = r₂')) → ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      patchHeight m p z s₁ r₁ + patchHeight m p z t₁ r₁' ≠ patchHeight m p z s₂ r₂ +
      patchHeight m p z t₂ r₂') → (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (t₂ : Fin m), ∀ (s₃ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₃ : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (((t : ℕ) : ZMod p) + (Fin.val s₂ : ZMod p)) - ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ + (ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₃ : ZMod p)) - ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ + (ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₁ : ZMod p)) - ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p)) → ∀ (a : ZMod p),
      ∀ (b₀ : ZMod p), ∀ (h : ZMod m), (∀ (s : Fin m), ∀ (s' : Fin m),
      ((Fin.val s + Fin.val s' : ℕ) : ZMod m) = h → Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p)
      (ZMod p)) (Prod (ZMod p) (ZMod p))) => Prod.fst r ∈ patchedClass m p ((t : ℕ) : ZMod p) z s ∧
      Prod.snd r ∈ patchedClass m p ((t : ℕ) : ZMod p) z s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 6) ∧ Finset.sum (Finset.filter (fun (st : Prod (Fin m)
      (Fin m)) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀ ∧ (Prod.fst st = Prod.snd st ∨
      ∃ (st' : Prod (Fin m) (Fin m)), ((Fin.val (Prod.fst st') + Fin.val (Prod.snd st') : ℕ) : ZMod m) =
      h ∧ ∃ (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))),
      Prod.fst r' ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.fst st') ∧
      Prod.snd r' ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.snd st') ∧
      Prod.fst r' + Prod.snd r' = Prod.mk a b₀ ∧ r' ≠ r ∧ Prod.fst st' = Prod.fst st ∧
      C (Prod.fst (Prod.fst r') * ZMod.inv p ((t + Fin.val (Prod.fst st') : ℕ) : ZMod p)) =
      C (Prod.fst (Prod.fst r) * ZMod.inv p ((t + Fin.val (Prod.fst st) : ℕ) : ZMod p)))))) ≤
      4 * k + 12 := by
  intro m hm k hk ε hε t ht q hq_pr _ hq_ex hq_ndiv b n hn_sqf hn_nsq hratio
  have hdist_r := planeRatio_global_distinct m hm t ht q hq_pr (fun s => (hq_ex s).1) hq_ndiv
  rcases singlePlane_twoList_color_exists m hm k hk ε hε t ht q hq_pr (fun s => (hq_ex s).1) hq_ndiv
    b n (fun j => (hn_sqf j).1) hn_nsq hratio with ⟨C_col, p₀, hCc, hp0m, hp0t, hcol_ex⟩
  refine ⟨hdist_r, C_col, p₀, hCc, hp0m, hp0t, fun p hp hp_ge hjac hroots => ?_⟩
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hp_ne0 : NeZero p := ⟨hp.ne_zero⟩
  have hm_ne0 : NeZero m := ⟨by omega⟩
  have hp2 : p ≠ 2 := by have : 2 ^ 7 ≤ m ^ 7 := Nat.pow_le_pow_left hm 7; omega
  have h2tm : 2 * (t + m) + 1 ≤ p := le_trans hp0t hp_ge
  rcases hcol_ex p hp hp_ge hroots with ⟨M, C, hM1, hMbd, hsep⟩
  refine ⟨M, C, hM1, hMbd, fun z hdist hno3zz hno3pz a b₀ h => ?_⟩
  set t₀ : ZMod p := (t : ZMod p)
  set F := patchedClass m p t₀ z
  set P := patchedParabolaPart m p t₀
  let u : Fin m → ZMod p := fun s => ((t + s.val : ℕ) : ZMod p)
  have hu_cast : ∀ (s : Fin m), t₀ + (s.val : ZMod p) = u s := fun s => (Nat.cast_add t s.val).symm
  have hu_nz : ∀ (s : Fin m), t₀ + (s.val : ZMod p) ≠ 0 := fun s h0 => by
    rw [hu_cast] at h0; exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := s.isLt; omega) ((ZMod.natCast_eq_zero_iff (t + s.val) p).mp h0)
  have hu_sum_nz : ∀ (s s' : Fin m), (t₀ + (s.val : ZMod p)) + (t₀ + (s'.val : ZMod p)) ≠ 0 := fun s s' h0 => by
    rw [hu_cast, hu_cast, ← Nat.cast_add] at h0
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := s.isLt; have := s'.isLt; omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hreps := singlePlane_patchedClass_rep_le_six m hm p hp hp2 t₀ hu_nz hu_sum_nz z hdist hno3zz hno3pz a b₀ h
  refine ⟨hreps.2.1, ?_⟩
  set S : Finset (Fin m × Fin m) := Finset.univ.filter fun st => ((st.1.val + st.2.val : ℕ) : ZMod m) = h
  have hS_snd : ∀ st st', st ∈ S → st' ∈ S → st'.1 = st.1 → st' = st := by
    intro st st' hst hst' hf
    have h1 : (st.1.val : ZMod m) + st.2.val = h := by simpa [Nat.cast_add] using (Finset.mem_filter.mp hst).2
    have h2 : (st'.1.val : ZMod m) + st'.2.val = h := by simpa [Nat.cast_add] using (Finset.mem_filter.mp hst').2
    rw [hf] at h2
    have hv := congrArg ZMod.val (add_left_cancel (h2.trans h1.symm))
    rw [ZMod.val_natCast_of_lt st'.2.isLt, ZMod.val_natCast_of_lt st.2.isLt] at hv
    exact Prod.ext hf (Fin.ext hv)
  let BadPred (st : Fin m × Fin m) (r : (ZMod p × ZMod p) × (ZMod p × ZMod p)) : Prop :=
    r.1 ∈ F st.1 ∧ r.2 ∈ F st.2 ∧ r.1 + r.2 = (a, b₀) ∧
    (st.1 = st.2 ∨ ∃ st' : Fin m × Fin m, ((st'.1.val + st'.2.val : ℕ) : ZMod m) = h ∧
      ∃ r' : (ZMod p × ZMod p) × (ZMod p × ZMod p), r'.1 ∈ F st'.1 ∧ r'.2 ∈ F st'.2 ∧ r'.1 + r'.2 = (a, b₀) ∧
        r' ≠ r ∧ st'.1 = st.1 ∧ C (r'.1.1 * ZMod.inv p (u st'.1)) = C (r.1.1 * ZMod.inv p (u st.1)))
  -- Case 1: (a, b₀) = (0, 0) has zero bad pairs.
  by_cases hab0 : a = 0 ∧ b₀ = 0
  · have hsum0 : S.sum (fun st => (Set.ofPred (BadPred st)).ncard) = 0 := Finset.sum_eq_zero fun st hst => by
      have hcard := hreps.2.2.1 hab0 st.1 st.2
      have hemp : Set.ofPred (BadPred st) = ∅ := by
        ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hr1, hr2, hsum, hbad⟩
        by_cases hd : st.1 = st.2
        · have hpos : 0 < (Set.ofPred fun r0 : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r0.1 ∈ F st.1 ∧ r0.2 ∈ F st.2 ∧ r0.1 + r0.2 = (a, b₀)).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr1, hr2, hsum⟩
          rw [hd] at hpos hcard; dsimp only [F] at hpos; simp only [decide_true, Bool.cond_true] at hcard; omega
        · simp only [hd, decide_false, Bool.cond_false] at hcard
          rcases hbad with hd' | ⟨st', hst'_m, r', hr'1, hr'2, hsum', hne, hf, _⟩
          · exact hd hd'
          · rw [hS_snd st st' hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst'_m⟩) hf] at hr'1 hr'2
            have hsub : ({r, r'} : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p))) ⊆
                Set.ofPred fun r0 => r0.1 ∈ F st.1 ∧ r0.2 ∈ F st.2 ∧ r0.1 + r0.2 = (a, b₀) := fun x hx => by
              rcases hx with rfl | rfl; exact ⟨hr1, hr2, hsum⟩; exact ⟨hr'1, hr'2, hsum'⟩
            have h2le : 2 ≤ (Set.ofPred fun r0 : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r0.1 ∈ F st.1 ∧ r0.2 ∈ F st.2 ∧ r0.1 + r0.2 = (a, b₀)).ncard :=
              le_trans (le_of_eq (Set.ncard_pair hne.symm).symm) (Set.ncard_le_ncard hsub (Set.toFinite _))
            dsimp only [F] at h2le; omega
      rw [hemp, Set.ncard_empty]
    change S.sum (fun st => (Set.ofPred (BadPred st)).ncard) ≤ _; rw [hsum0]; omega
  -- Case 2: (a, b₀) ≠ (0, 0), partition bad pairs into B₁ ∪ B₂ ∪ B₃ ∪ B₄.
  classical
  have hsum_cases : ∀ st ∈ S, st.1.val + st.2.val = ZMod.val h ∨ st.1.val + st.2.val = ZMod.val h + m := fun st hst => by
    have hv : (st.1.val + st.2.val) % m = ZMod.val h := by
      have := congrArg ZMod.val (Finset.mem_filter.mp hst).2; rw [ZMod.val_natCast] at this; exact this
    have hdiv := Nat.div_add_mod (st.1.val + st.2.val) m
    have hq : (st.1.val + st.2.val) / m < 2 := Nat.div_lt_of_lt_mul (by have := st.1.isLt; have := st.2.isLt; omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq) with h0 | h1
    · left; rw [h0, mul_zero, zero_add, hv] at hdiv; exact hdiv.symm
    · right; rw [h1, mul_one, hv] at hdiv; omega
  let BadAll : Finset ((Fin m × Fin m) × ((ZMod p × ZMod p) × (ZMod p × ZMod p))) :=
    Finset.univ.filter fun x => x.1 ∈ S ∧ BadPred x.1 x.2
  have hsum_Bad : S.sum (fun st => (Set.ofPred (BadPred st)).ncard) = BadAll.card := by
    have hfib : ∀ st ∈ S, (Set.ofPred (BadPred st)).ncard = (BadAll.filter fun x => x.1 = st).card := fun st hst => by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun r _ => (st, r)) (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hr⟩, rfl⟩)
        (fun _ _ _ _ heq => congrArg Prod.snd heq) fun x hx => ?_
      have hx' := Finset.mem_filter.mp hx; have hxa := (Finset.mem_filter.mp hx'.1).2.2; rw [hx'.2] at hxa
      exact ⟨x.2, hxa, Prod.ext hx'.2.symm rfl⟩
    rw [Finset.sum_congr rfl hfib]; symm
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := BadAll) (t := S) fun x hx => (Finset.mem_filter.mp hx).2.1
  let PPCol (st : Fin m × Fin m) (r : (ZMod p × ZMod p) × (ZMod p × ZMod p)) : Prop :=
    ∃ r' : (ZMod p × ZMod p) × (ZMod p × ZMod p), r'.1 ∈ P st.1 ∧ r'.2 ∈ P st.2 ∧ r'.1 + r'.2 = (a, b₀) ∧ r' ≠ r ∧
      C (r'.1.1 * ZMod.inv p (u st.1)) = C (r.1.1 * ZMod.inv p (u st.1))
  let B₁ := BadAll.filter fun x => x.2.1 ∈ P x.1.1 ∧ x.2.2 ∈ P x.1.2 ∧ x.1.1 = x.1.2
  let B₂ := BadAll.filter fun x => x.2.1 ∈ P x.1.1 ∧ x.2.2 ∈ P x.1.2 ∧ x.1.1 ≠ x.1.2 ∧ PPCol x.1 x.2
  let B₃ : Finset ((Fin m × Fin m) × ((ZMod p × ZMod p) × (ZMod p × ZMod p))) :=
    Finset.univ.filter fun x => x.1 ∈ S ∧ x.2.1 ∈ F x.1.1 ∧ x.2.2 ∈ F x.1.2 ∧ x.2.1 + x.2.2 = (a, b₀) ∧ ¬ (x.2.1 ∈ P x.1.1 ∧ x.2.2 ∈ P x.1.2)
  let B₄ := BadAll.filter fun x => x.2.1 ∈ P x.1.1 ∧ x.2.2 ∈ P x.1.2 ∧ x.1.1 ≠ x.1.2 ∧ ¬ PPCol x.1 x.2
  have hcover : BadAll ⊆ ((B₁ ∪ B₂) ∪ B₃) ∪ B₄ := fun x hx => by
    have hxm := (Finset.mem_filter.mp hx).2
    by_cases hpp : x.2.1 ∈ P x.1.1 ∧ x.2.2 ∈ P x.1.2
    · by_cases hd : x.1.1 = x.1.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hpp.1, hpp.2, hd⟩)))
      · by_cases hc : PPCol x.1 x.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hpp.1, hpp.2, hd, hc⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hpp.1, hpp.2, hd, hc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm.1, hxm.2.1, hxm.2.2.1, hxm.2.2.2.1, hpp⟩))
  -- Helper: any subset of PP pairs has ≤ 2 elements per fiber st.
  have hPP_fib_le2 : ∀ (T : Finset ((Fin m × Fin m) × ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) (st : Fin m × Fin m),
      (∀ x ∈ T, x.2.1 ∈ P x.1.1 ∧ x.2.2 ∈ P x.1.2 ∧ x.2.1 + x.2.2 = (a, b₀)) → (T.filter fun x => x.1 = st).card ≤ 2 := by
    intro T st hT; rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard_of_injOn Prod.snd (fun x hx => ?_) (fun x1 h1 x2 h2 heq =>
      Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)) (hreps.1 st.1 st.2)
    have hx' := Finset.mem_filter.mp hx; have := hT x hx'.1; rw [← hx'.2]; exact this
  -- Bound B₁ ≤ 4.
  have hB1_le : B₁.card ≤ 4 := by
    let Diag := S.filter fun st => st.1 = st.2
    have hDiag2 : Diag.card ≤ 2 := by
      have hsub : Diag.image (fun st => st.1.val + st.2.val) ⊆ {ZMod.val h, ZMod.val h + m} := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨st, hst, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsum_cases st (Finset.mem_filter.mp hst).1
      have hinj : Set.InjOn (fun st : Fin m × Fin m => st.1.val + st.2.val) (Diag : Set _) := fun p1 h1 p2 h2 heq => by
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
        have h12 : p1.1 = p2.1 := Fin.ext (by have := congrArg Fin.val e1; have := congrArg Fin.val e2; dsimp only at heq; omega)
        exact Prod.ext h12 (by rw [← e1, ← e2, h12])
      exact le_trans (le_of_eq (Finset.card_image_of_injOn hinj).symm) (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B₁) (t := Diag)
      fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1, (Finset.mem_filter.mp hx).2.2.2⟩]
    have hle := Finset.sum_le_sum (s := Diag) fun st _ => hPP_fib_le2 B₁ st fun x hx =>
      ⟨(Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.2.2.1⟩
    rw [Finset.sum_const, smul_eq_mul] at hle; omega
  -- Bound B₃ ≤ 4.
  have hB3_le : B₃.card ≤ 4 := by
    have hfib : ∀ st ∈ S, (B₃.filter fun x => x.1 = st).card =
        (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r.1 ∈ F st.1 ∧ r.2 ∈ F st.2 ∧ r.1 + r.2 = (a, b₀) ∧ ¬ (r.1 ∈ P st.1 ∧ r.2 ∈ P st.2)).ncard := fun st hst => by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun x _ => x.2) (fun x hx => by have hx' := Finset.mem_filter.mp hx; have hb := (Finset.mem_filter.mp hx'.1).2.2; rw [← hx'.2]; exact hb)
        (fun x1 x2 h1 h2 heq => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
        (fun r hr => ⟨(st, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hr⟩, rfl⟩, rfl⟩)
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B₃) (t := S) (fun x hx => (Finset.mem_filter.mp hx).2.1), Finset.sum_congr rfl hfib]
    exact hreps.2.2.2 (not_and_or.mp hab0)
  -- Bound B₄ ≤ B₃ ≤ 4 by injecting into B₃.
  have hB4_le : B₄.card ≤ 4 := by
    have hwit : ∀ x ∈ B₄, ∃ r', (x.1, r') ∈ B₃ ∧ C (r'.1.1 * ZMod.inv p (u x.1.1)) = C (x.2.1.1 * ZMod.inv p (u x.1.1)) := fun x hx => by
      have hb4 := Finset.mem_filter.mp hx; have hba := (Finset.mem_filter.mp hb4.1).2
      rcases hba.2.2.2.2 with hd | ⟨st', hst'_m, r', hr'1, hr'2, hs', hne, hf, hc⟩
      · exact False.elim (hb4.2.2.2.1 hd)
      · have hst_eq := hS_snd x.1 st' hba.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst'_m⟩) hf; subst hst_eq
        exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba.1, hr'1, hr'2, hs', fun hpp' => hb4.2.2.2.2 ⟨r', hpp'.1, hpp'.2, hs', hne, hc⟩⟩, hc⟩
    refine le_trans (Finset.card_le_card_of_injOn (fun x => if hx : x ∈ B₄ then (x.1, Classical.choose (hwit x hx)) else x)
      (fun x hx => by have hx' : x ∈ B₄ := hx; simp only [hx', dite_true]; exact Finset.mem_coe.mpr (Classical.choose_spec (hwit x hx')).1) ?_) hB3_le
    intro x1 h1 x2 h2 heq
    have hx1 : x1 ∈ B₄ := h1; have hx2 : x2 ∈ B₄ := h2; simp only [hx1, hx2, dite_true] at heq
    have hst : x1.1 = x2.1 := (Prod.mk.inj heq).1; have hr' : Classical.choose (hwit x1 hx1) = Classical.choose (hwit x2 hx2) := (Prod.mk.inj heq).2
    have hc12 : C (x2.2.1.1 * ZMod.inv p (u x1.1.1)) = C (x1.2.1.1 * ZMod.inv p (u x1.1.1)) := by
      have h2c := (Classical.choose_spec (hwit x2 hx2)).2; rw [← hr', ← hst] at h2c
      exact h2c.symm.trans (Classical.choose_spec (hwit x1 hx1)).2
    refine Prod.ext hst (by_contra fun hne => ?_)
    have hb2 := Finset.mem_filter.mp hx2; have hpp2 := hb2.2; rw [← hst] at hpp2
    exact (Finset.mem_filter.mp hx1).2.2.2.2 ⟨x2.2, hpp2.1, hpp2.2.1, (Finset.mem_filter.mp hb2.1).2.2.2.2.1, Ne.symm hne, hc12⟩
  -- Bound B₂ ≤ 4 * (k - 1) across the two integer-sum fibers H ∈ {h₀, h₀ + m}.
  have hB2_le : B₂.card ≤ 4 * (k - 1) := by
    let B₂H (H : ℕ) := B₂.filter fun x => x.1.1.val + x.1.2.val = H
    have hsub : B₂ ⊆ B₂H (ZMod.val h) ∪ B₂H (ZMod.val h + m) := fun x hx => by
      rcases hsum_cases x.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
    have hH_bd : ∀ H, (B₂H H).card ≤ 2 * (k - 1) := fun H => by
      let Proj := (B₂H H).image Prod.fst
      have hProj_lt : Proj.card < k := by
        by_cases hneP : Proj.Nonempty
        · rcases hneP with ⟨st1, hst1⟩
          rcases Finset.mem_image.mp hst1 with ⟨x1, hx1, hx1f⟩
          have hH1 : st1.1.val + st1.2.val = H := by rw [← hx1f]; exact (Finset.mem_filter.mp hx1).2
          set W : ZMod p := ((2 * t + H : ℕ) : ZMod p)
          set Δ : ZMod p := W * b₀ - a ^ 2
          have hW_eq : ∀ st : Fin m × Fin m, st.1.val + st.2.val = H → (t₀ + st.1.val) + (t₀ + st.2.val) = W := fun st hstH => by
            rw [hu_cast, hu_cast, ← Nat.cast_add]; dsimp only [W]; congr 1; omega
          have hW_nz : W ≠ 0 := by rw [← hW_eq st1 hH1]; exact hu_sum_nz st1.1 st1.2
          have hroot : ∀ st ∈ Proj, st.1 ≠ st.2 ∧ ∃ t₁ : ZMod p, t₁ ≠ 0 ∧
              t₁ ^ 2 = u st.2 * ZMod.inv p (u st.1) * Δ ∧ C (a * ZMod.inv p W + t₁ * ZMod.inv p W) = C (a * ZMod.inv p W - t₁ * ZMod.inv p W) := by
            intro st hst
            rcases Finset.mem_image.mp hst with ⟨x, hx, hxf⟩
            have hxh := Finset.mem_filter.mp hx; have hb2 := Finset.mem_filter.mp hxh.1; have hba := (Finset.mem_filter.mp hb2.1).2.2
            have hstH : st.1.val + st.2.val = H := by rw [← hxf]; exact hxh.2
            have hne_st : st.1 ≠ st.2 := by rw [← hxf]; exact hb2.2.2.2.1
            have hpp1 : x.2.1 ∈ P st.1 := by rw [← hxf]; exact hb2.2.1
            have hpp2 : x.2.2 ∈ P st.2 := by rw [← hxf]; exact hb2.2.2.1
            rcases (by rw [← hxf]; exact hb2.2.2.2.2 : PPCol st x.2) with ⟨r', hr'1, hr'2, hs', hne_r', hc'⟩
            set u1 := t₀ + (st.1.val : ZMod p); set u2 := t₀ + (st.2.val : ZMod p)
            have hsr : (x.2.1.1, x.2.1.1 ^ 2 * ZMod.inv p u1) + (x.2.2.1, x.2.2.1 ^ 2 * ZMod.inv p u2) = (a, b₀) := by
              have h1 : (x.2.1.1, x.2.1.1 ^ 2 * ZMod.inv p u1) = x.2.1 := Prod.ext rfl hpp1.2.symm
              have h2 : (x.2.2.1, x.2.2.1 ^ 2 * ZMod.inv p u2) = x.2.2 := Prod.ext rfl hpp2.2.symm
              rw [h1, h2]; exact hba.2.2.1
            have hsr' : (r'.1.1, r'.1.1 ^ 2 * ZMod.inv p u1) + (r'.2.1, r'.2.1 ^ 2 * ZMod.inv p u2) = (a, b₀) := by
              have h1 : (r'.1.1, r'.1.1 ^ 2 * ZMod.inv p u1) = r'.1 := Prod.ext rfl hr'1.2.symm
              have h2 : (r'.2.1, r'.2.1 ^ 2 * ZMod.inv p u2) = r'.2 := Prod.ext rfl hr'2.2.symm
              rw [h1, h2]; exact hs'
            have hi1 := (scaledParabola_sum_iff_sq p hp u1 u2 (hu_nz st.1) (hu_nz st.2) (hu_sum_nz st.1 st.2) a b₀ x.2.1.1 x.2.2.1).mp hsr
            have hi2 := (scaledParabola_sum_iff_sq p hp u1 u2 (hu_nz st.1) (hu_nz st.2) (hu_sum_nz st.1 st.2) a b₀ r'.1.1 r'.2.1).mp hsr'
            set t₁ := (u1 + u2) * x.2.1.1 * ZMod.inv p u1 - a
            have ht1_nz : t₁ ≠ 0 := fun ht0 => by
              have hr0 := eq_zero_of_pow_eq_zero (by rw [hi2.2, ← hi1.2, ht0]; ring : ((u1 + u2) * r'.1.1 * ZMod.inv p u1 - a) ^ 2 = 0)
              have hfst := mul_left_cancel₀ (hu_sum_nz st.1 st.2) (mul_right_cancel₀ (inv_ne_zero (hu_nz st.1)) ((sub_eq_zero.mp hr0).trans (sub_eq_zero.mp ht0).symm))
              have ha2 := hi2.1; rw [hfst] at ha2
              have hsnd := add_left_cancel (ha2.trans hi1.1.symm)
              exact hne_r' (Prod.ext (Prod.ext hfst (by rw [hr'1.2, hpp1.2, hfst])) (Prod.ext hsnd (by rw [hr'2.2, hpp2.2, hsnd])))
            rcases scaledParabola_offDiag_pair p hp hp2 u1 u2 (hu_nz st.1) (hu_nz st.2) (hu_sum_nz st.1 st.2) a b₀ t₁ hi1.2 ht1_nz with
              ⟨xa, ya, xb, yb, _, hxa, hxb, _, _, hall⟩
            have hcol_ab : C (xa * ZMod.inv p u1) = C (xb * ZMod.inv p u1) := by
              rw [← hu_cast st.1] at hc'
              rcases hall x.2.1.1 x.2.2.1 hsr with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hall r'.1.1 r'.2.1 hsr' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
              · exact False.elim (hne_r' (Prod.ext (Prod.ext (h2a.trans h1a.symm) (by rw [hr'1.2, hpp1.2, h2a, h1a])) (Prod.ext (h2b.trans h1b.symm) (by rw [hr'2.2, hpp2.2, h2b, h1b]))))
              · rw [h2a, h1a] at hc'; exact hc'.symm
              · rw [h2a, h1a] at hc'; exact hc'
              · exact False.elim (hne_r' (Prod.ext (Prod.ext (h2a.trans h1a.symm) (by rw [hr'1.2, hpp1.2, h2a, h1a])) (Prod.ext (h2b.trans h1b.symm) (by rw [hr'2.2, hpp2.2, h2b, h1b]))))
            rw [hxa, hxb, hW_eq st hstH] at hcol_ab
            have hsq := hi1.2
            have hu1c : u1 = u st.1 := hu_cast st.1; have hu2c : u2 = u st.2 := hu_cast st.2
            rw [hW_eq st hstH, hu1c, hu2c] at hsq
            exact ⟨hne_st, t₁, ht1_nz, hsq, hcol_ab⟩
          rcases hroot st1 hst1 with ⟨_, w1, hw1_nz, hw1_sq, _⟩
          have hΔ_nz : Δ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hw1_sq; exact hw1_nz (eq_zero_of_pow_eq_zero hw1_sq)
          set σ := ε st1.1 * ε st1.2
          have hσ : σ = 1 ∨ σ = -1 := by rcases hε st1.1 with h1 | h1 <;> rcases hε st1.2 with h2 | h2 <;> simp [σ, h1, h2]
          set Δs := Δ * (ZMod.inv p W) ^ 2
          have hsub_sep : (Proj : Set (Fin m × Fin m)) ⊆ Set.ofPred fun st =>
              st.1 ≠ st.2 ∧ ε st.1 * ε st.2 = σ ∧ ∃ δ_s, δ_s ^ 2 = u st.2 * ZMod.inv p (u st.1) * Δs ∧ C (a * ZMod.inv p W + δ_s) = C (a * ZMod.inv p W - δ_s) := by
            intro st hst; rcases hroot st hst with ⟨hne, t₁, _, ht1_sq, hcol⟩
            have hu' : ∀ s, u s ≠ 0 := fun s => by rw [← hu_cast]; exact hu_nz s
            have hrat : (t₁ * ZMod.inv p w1) ^ 2 = (u st.2 * u st1.1) * ZMod.inv p (u st.1 * u st1.2) := by
              have ha := hu' st.1; have hb := hu' st.2; have hc := hu' st1.1; have hd := hu' st1.2
              change (t₁ * w1⁻¹) ^ 2 = (u st.2 * u st1.1) * (u st.1 * u st1.2)⁻¹
              rw [mul_pow, inv_pow, ht1_sq, hw1_sq]
              change (u st.2 * (u st.1)⁻¹ * Δ) * (u st1.2 * (u st1.1)⁻¹ * Δ)⁻¹ = (u st.2 * u st1.1) * (u st.1 * u st1.2)⁻¹
              field_simp [ha, hb, hc, hd, hΔ_nz]
            have hsg := (zmod_ratio_isSquare_iff_signs p hp hp2 (u st.1) (u st.2) (u st1.1) (u st1.2) (hu' _) (hu' _) (hu' _) (hu' _)
              (ε st.1) (ε st.2) (ε st1.1) (ε st1.2) (hε _) (hε _) (hε _) (hε _) (hjac _) (hjac _) (hjac _) (hjac _)).mp ⟨_, hrat⟩
            exact ⟨hne, hsg, t₁ * ZMod.inv p W, by rw [mul_pow, ht1_sq]; dsimp only [Δs]; ring, hcol⟩
          rw [← Set.ncard_coe_finset]
          exact lt_of_le_of_lt (Set.ncard_le_ncard hsub_sep (Set.toFinite _)) (hsep σ hσ (a * ZMod.inv p W) Δs (mul_ne_zero hΔ_nz (pow_ne_zero 2 (inv_ne_zero hW_nz))))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hneP, Finset.card_empty]; omega
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B₂H H) (t := Proj) fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩]
      have hle : Proj.sum (fun st => ((B₂H H).filter fun x => x.1 = st).card) ≤ Proj.sum (fun _ => 2) :=
        Finset.sum_le_sum fun st _ => hPP_fib_le2 (B₂H H) st fun x hx =>
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.1,
           (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.2.2.2.1⟩
      rw [Finset.sum_const, smul_eq_mul] at hle; omega
    have hu := Finset.card_union_le (B₂H (ZMod.val h)) (B₂H (ZMod.val h + m))
    have hc := Finset.card_le_card hsub; have h1 := hH_bd (ZMod.val h); have h2 := hH_bd (ZMod.val h + m); omega
  -- Combine all four bounds: |BadAll| ≤ 4 + 4*(k - 1) + 4 + 4 = 4*k + 8 ≤ 4*k + 12.
  change S.sum (fun st => (Set.ofPred (BadPred st)).ncard) ≤ _
  rw [hsum_Bad]
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le ((B₁ ∪ B₂) ∪ B₃) B₄
  have h3 := Finset.card_union_le (B₁ ∪ B₂) B₃
  have h4 := Finset.card_union_le B₁ B₂
  omega

/-- For any δ ∈ (0, 1/2), constructs hierarchical 16-plane parameters m_i, k_i, slope offsets t_i, a
single reduced arithmetic progression a₀ mod M₀ with 8 ∣ M₀ and bounded prime-interval factor C_m >
1, patch-height tables z p i, and universal two-list colorings C p i : ZMod p → Fin (M p i)
simultaneously realizing all flatness, disjointness, affine-line, per-class multiplicity ≤ 6,
bad-pair ≤ 4 k_i + 12, and quantitative budget bounds. -/
theorem multiPlane_ap_color_realization :
    ∀ (δ : ℝ), (0 : ℝ) < δ → δ < (1 : ℝ) / (2 : ℝ) → ∃ (m : Fin 16 → ℕ), ∃ (k : Fin 16 → ℕ),
      ∃ (t : Fin 16 → ℕ), ∃ (a₀ : ℕ), ∃ (M₀ : ℕ), ∃ (C_m : ℝ), ∃ (N_m : ℕ), ∃ (C_col : Fin 16 → ℝ),
      ∃ (p₀ : ℕ), ∃ (z : ∀ (p : ℕ), ∀ (i : Fin 16), Fin (m i) → Fin (m i) → ZMod p), ∃ (M : ℕ → Fin 16 →
      ℕ), ∃ (C : ∀ (p : ℕ), ∀ (i : Fin 16), ZMod p → Fin (M p i)), (∀ (i : Fin 16), 2 ≤ m i ∧
      k i = Nat.ceil (Real.rpow ((m i : ℕ) : ℝ) ((3 : ℝ) / (4 : ℝ))) ∧ 1 ≤ t i ∧ (0 : ℝ) < C_col i ∧
      3 * (m i) ^ (7 : ℕ) ≤ p₀ ∧ 2 * (t i + m i) + 1 ≤ p₀) ∧ 1 ≤ M₀ ∧ M₀ % 8 = 0 ∧ Nat.Coprime a₀ M₀ ∧
      (1 : ℝ) < C_m ∧ (∀ (N : ℕ), N_m ≤ N → ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ N < p ∧
      (p : ℝ) ≤ C_m * (N : ℝ) ∧ p₀ ≤ p) ∧ ∀ (L : Fin 16 →
      ℝ), (∀ (i : Fin 16), L i = ((m i : ℕ) : ℝ) - ((8 : ℝ) * Real.sqrt (((m i : ℕ) : ℝ) * Real.log
      ((m i : ℕ) : ℝ)) + (6 : ℝ))) → ∀ (U_b : Fin 16 → ℝ), (∀ (i : Fin 16), U_b i =
      ((m i : ℕ) : ℝ) + ((8 : ℝ) * Real.sqrt (((m i : ℕ) : ℝ) * Real.log ((m i : ℕ) : ℝ)) + (6 : ℝ))) →
      ∀ (N_nd : Fin 16 → ℕ), (∀ (i : Fin 16), N_nd i = (2 : ℕ) ^ (50 : ℕ) * Finset.prod (Finset.filter
      (fun (j : Fin 16) => Fin.val j ≤ Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      (2 : ℕ) * m j)) → (∀ (i : Fin 16), (0 : ℝ) < L i ∧ U_b i < (2 : ℝ) * ((m i : ℕ) : ℝ)) ∧
      Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => U_b i / L i) ≤
      (1 : ℝ) + δ / (20 : ℝ) ∧ Finset.sum (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun
      (j : Fin 16) => U_b j / L j)) ≤ δ / (20 : ℝ) ∧ Finset.sum (Finset.univ : Finset (Fin 16)) (fun
      (i : Fin 16) => (((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ (2 : ℕ) : ℕ) : ℝ))) ≤ δ / (4 : ℝ) ∧
      (∀ (p : ℕ), Nat.Prime p → Nat.ModEq M₀ p a₀ → p₀ ≤ p →
      ∀ (i : Fin 16), (∀ (s : Fin (m i)), Set.ncard (patchedClass (m i) p ((t i : ℕ) : ZMod p)
      (z p i) s) = p + m i - 2) ∧ (∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' →
      ∀ (q₀ : Prod (ZMod p) (ZMod p)), ¬ (q₀ ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s ∧
      q₀ ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s')) ∧ (∀ (α : ZMod p), ∀ (β : ZMod p),
      ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p)) →
      Set.ncard (Set.ofPred (fun (q₀ : Prod (ZMod p) (ZMod p)) => α * Prod.fst q₀ + β * Prod.snd q₀ =
      γ ∧ (∃ (s : Fin (m i)), q₀ ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s))) ≤
      m i * (m i + 1)) ∧ (∀ (a : ZMod p), ∀ (b₀ : ZMod p),
      ∀ (h : ZMod (m i)), L i ≤ ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ∧
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ U_b i) ∧ 1 ≤ M p i ∧
      ((M p i : ℕ) : ℝ) ≤ C_col i * Real.rpow (p : ℝ) ((2 : ℝ) / (((k i) ^ (2 : ℕ) : ℕ) : ℝ)) ∧
      (∀ (a : ZMod p), ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)), (∀ (s : Fin (m i)),
      ∀ (s' : Fin (m i)), ((Fin.val s + Fin.val s' : ℕ) : ZMod (m i)) = h →
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 6) ∧ Finset.sum (Finset.filter (fun (st : Prod (Fin
      (m i)) (Fin (m i))) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀ ∧ (Prod.fst st = Prod.snd st ∨
      ∃ (st' : Prod (Fin (m i)) (Fin (m i))), ((Fin.val (Prod.fst st') + Fin.val
      (Prod.snd st') : ℕ) : ZMod (m i)) = h ∧ ∃ (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))), Prod.fst r' ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st') ∧
      Prod.snd r' ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st') ∧
      Prod.fst r' + Prod.snd r' = Prod.mk a b₀ ∧ r' ≠ r ∧ Prod.fst st' = Prod.fst st ∧
      C p i (Prod.fst (Prod.fst r') * ZMod.inv p ((t i + Fin.val (Prod.fst st') : ℕ) : ZMod p)) =
      C p i (Prod.fst (Prod.fst r) * ZMod.inv p ((t i + Fin.val (Prod.fst st) : ℕ) : ZMod p)))))) ≤
      4 * k i + 12)) := by
  intro δ hδ_pos hδ_lt
  rcases hierarchical_plane_params δ hδ_pos hδ_lt with ⟨m, k, hmk, hbudgets⟩
  have hm : ∀ i, 2 ≤ m i := fun i => (hmk i).1
  have hk_ge1 : ∀ i, 1 ≤ k i := fun i => by
    rw [(hmk i).2]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (by have := hm i; omega : 0 < m i)) _)
  -- Choose balanced ±1 signs, private primes, simultaneous QR AP, generators, and per-plane coloring bounds.
  have hbal := fun i => exists_balanced_signs (m i) (hm i)
  let ε : ∀ i, Fin (m i) → ℤ := fun i => Classical.choose (hbal i)
  have hε_pm := fun i => (Classical.choose_spec (hbal i)).1
  have hε_bal := fun i => (Classical.choose_spec (hbal i)).2
  rcases ap_multiPlane_private_primes_t 16 m hm with ⟨t, q, ht, hq_pr, hq_ne_i, hq_ne_s, hq_ex, hq_nd_s, hq_nd_i⟩
  rcases ap_multiPlane_qr_congruence 16 m hm ε hε_pm t ht q hq_pr hq_ne_i hq_ne_s hq_ex hq_nd_s hq_nd_i with
    ⟨a₀, M₀, hM0_pos, hM0_8, hcop, _, hqr_spec⟩
  have hgen := fun i => ap_plane_generators_and_ratios (m i) (hm i) (ε i) (hε_pm i) (t i) (ht i) (q i)
    (fun s => (hq_pr i s).1) (hq_ne_s i) (hq_ex i) (hq_nd_s i)
  let b := fun i => Classical.choose (hgen i)
  let n := fun i => Classical.choose (Classical.choose_spec (hgen i))
  have hn_sp := fun i => Classical.choose_spec (Classical.choose_spec (hgen i))
  have hcol1 := fun i => (singlePlane_collision_bound (m i) (hm i) (k i) (hk_ge1 i) (ε i) (hε_pm i) (t i) (ht i) (q i)
    (fun s => (hq_pr i s).1) (hq_ne_s i) (hq_ex i) (hq_nd_s i) (b i) (n i) (hn_sp i).1 (hn_sp i).2.1 (hn_sp i).2.2.2.2).2
  let C_col := fun i => Classical.choose (hcol1 i)
  let p0_i := fun i => Classical.choose (Classical.choose_spec (hcol1 i))
  have hcol1_sp := fun i => Classical.choose_spec (Classical.choose_spec (hcol1 i))
  rcases existsPrimeInBoundedMultiplicativeIntervalAP M₀ hM0_pos a₀ hcop with ⟨C_m, N_AP, hCm_gt1, hAP⟩
  set p₀ : ℕ := max (Finset.univ.sup fun i : Fin 16 => max (p0_i i) (max (3 * m i ^ 7) (2 * (t i + m i) + 1))) 3
  have hp0_i : ∀ i, p0_i i ≤ p₀ ∧ 3 * m i ^ 7 ≤ p₀ ∧ 2 * (t i + m i) + 1 ≤ p₀ := fun i => by
    have hs := le_trans (Finset.le_sup (f := fun j : Fin 16 => max (p0_i j) (max (3 * m j ^ 7) (2 * (t j + m j) + 1))) (Finset.mem_univ i)) (le_max_left _ 3)
    exact ⟨le_trans (le_max_left _ _) hs, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs⟩
  -- For any valid prime p in the AP with p ≥ p₀, realize slopes, Jacobi signs, and generator square roots.
  have hgood : ∀ p, Nat.Prime p → Nat.ModEq M₀ p a₀ → p₀ ≤ p → ∀ i,
      (∀ s : Fin (m i), ((t i + s.val : ℕ) : ZMod p) ≠ 0 ∧ jacobiSym (ZMod.val ((t i + s.val : ℕ) : ZMod p) : ℤ) p = ε i s) ∧
      (∀ s s' : Fin (m i), ((t i + s.val : ℕ) : ZMod p) + ((t i + s'.val : ℕ) : ZMod p) ≠ 0) ∧
      (∀ j : Fin (b i), ∃ r : ZMod p, r ^ 2 = (n i j : ZMod p)) := by
    intro p hp hp_mod hp_ge i
    have hqr := hqr_spec p hp hp_mod
    have hp2tm := le_trans (hp0_i i).2.2 hp_ge; have hti := ht i; have : NeZero p := ⟨hp.ne_zero⟩
    have hdvd_p : ∀ r, Nat.Prime r → ∀ S : Finset (Fin (m i)), r ∣ S.prod (fun x => t i + x.val) → ∃ s ∈ S, r ∣ t i + s.val := by
      intro r hr S; induction S using Finset.induction_on with
      | empty => intro hd; rw [Finset.prod_empty] at hd; exact False.elim (hr.ne_one (Nat.dvd_one.mp hd))
      | insert a s ha ih =>
        intro hd; rw [Finset.prod_insert ha] at hd
        rcases hr.dvd_mul.mp hd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
        · rcases ih h2 with ⟨x, hx, hd'⟩; exact ⟨x, Finset.mem_insert_of_mem hx, hd'⟩
    refine ⟨fun s => ?_, fun s s' h0 => ?_, fun j => ?_⟩
    · have hlt : t i + s.val < p := by have := s.isLt; omega
      exact ⟨fun h0 => Nat.not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff _ p).mp h0),
        by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact hqr.2.2.2.2 i s⟩
    · have hlt : (t i + s.val) + (t i + s'.val) < p := by have := s.isLt; have := s'.isLt; omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff _ p).mp (by rw [Nat.cast_add]; exact h0))
    · have hj1 : jacobiSym (n i j : ℤ) p = 1 :=
        (hn_sp i).2.2.2.1 p hp hqr.1 (hqr.2.2.1 i) (fun r hr hm' hne => by
          rcases hdvd_p r hr Finset.univ (Nat.dvd_of_mod_eq_zero hm') with ⟨s, _, hds⟩
          exact hqr.2.2.2.1 i s r hr (Nat.mod_eq_zero_of_dvd hds) fun i' s' hn' hreq => by
            by_cases hii : i' = i
            · subst hii; exact hne s' hn' hreq
            · subst hreq; exact hq_nd_i i' s' i s hii (Nat.mod_eq_zero_of_dvd hds)) j
      have hc := zmod_square_root_ncard_eq_jacobi p hp hqr.1 (n i j : ZMod p)
      rw [ZMod.val_natCast, Int.natCast_emod, ← jacobiSym.mod_left (n i j : ℤ) p, hj1] at hc
      exact (Set.ncard_pos (Set.toFinite (Set.ofPred fun r : ZMod p => r ^ 2 = (n i j : ZMod p)))).mp (by omega)
  -- Choose patch heights z p i and colorings (M p i, C p i) for every valid prime p.
  classical
  let Ok (p : ℕ) : Prop := Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ p₀ ≤ p
  have hz_ex := fun p (h : Ok p) i => exists_patch_heights (m i) (hm i) p h.1 (le_trans (hp0_i i).2.1 h.2.2) (t i : ZMod p)
    fun s => by rw [← Nat.cast_add]; exact ((hgood p h.1 h.2.1 h.2.2 i).1 s).1
  have hMC_ex := fun p (h : Ok p) i => (hcol1_sp i).2.2.2 p h.1 (le_trans (hp0_i i).1 h.2.2)
    (fun s => ((hgood p h.1 h.2.1 h.2.2 i).1 s).2) (hgood p h.1 h.2.1 h.2.2 i).2.2
  let z : ∀ p i, Fin (m i) → Fin (m i) → ZMod p := fun p i => if h : Ok p then Classical.choose (hz_ex p h i) else fun _ _ => 0
  let M : ℕ → Fin 16 → ℕ := fun p i => if h : Ok p then Classical.choose (hMC_ex p h i) else 1
  let C : ∀ p i, ZMod p → Fin (M p i) := fun p i =>
    if h : Ok p then fun x => Fin.cast (by dsimp only [M]; simp only [h, dite_true]) (Classical.choose (Classical.choose_spec (hMC_ex p h i)) x)
    else fun _ => Fin.cast (by dsimp only [M]; simp only [h, dite_false]) ⟨0, Nat.zero_lt_one⟩
  refine ⟨m, k, t, a₀, M₀, C_m, max N_AP p₀, C_col, p₀, z, M, C,
    fun i => ⟨hm i, (hmk i).2, ht i, (hcol1_sp i).1, (hp0_i i).2.1, (hp0_i i).2.2⟩,
    hM0_pos, hM0_8, hcop, hCm_gt1, ?_, fun L hL U_b hU N_nd hN => ?_⟩
  · intro N hN; rcases hAP N (le_trans (le_max_left _ _) hN) with ⟨p, hp, hm', hgt, hle⟩
    exact ⟨p, hp, hm', hgt, hle, by have := le_trans (le_max_right N_AP p₀) hN; omega⟩
  · have hbud := hbudgets L hL U_b hU N_nd hN
    refine ⟨hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2, fun p hp hp_mod hp_ge i => ?_⟩
    have hok : Ok p := ⟨hp, hp_mod, hp_ge⟩
    have hgr := hgood p hp hp_mod hp_ge i
    have hz_eq : z p i = Classical.choose (hz_ex p hok i) := by dsimp only [z]; simp only [hok, dite_true]
    have hz_sp := Classical.choose_spec (hz_ex p hok i); rw [← hz_eq] at hz_sp
    have hM_eq : M p i = Classical.choose (hMC_ex p hok i) := by dsimp only [M]; simp only [hok, dite_true]
    have hMC_sp := Classical.choose_spec (Classical.choose_spec (hMC_ex p hok i))
    have hC_eq : ∀ x y : ZMod p, C p i x = C p i y ↔
        Classical.choose (Classical.choose_spec (hMC_ex p hok i)) x = Classical.choose (Classical.choose_spec (hMC_ex p hok i)) y := fun x y => by
      dsimp only [C]; simp only [hok, dite_true]
      exact ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
    have hp_m7 := le_trans (hp0_i i).2.1 hp_ge
    have hp2 : p ≠ 2 := by have : 2 ^ 7 ≤ m i ^ 7 := Nat.pow_le_pow_left (hm i) 7; omega
    have hmi_lt : m i < p := by have := Nat.le_self_pow (by omega : 7 ≠ 0) (m i); omega
    have hc : ∀ s : Fin (m i), ((t i : ℕ) : ZMod p) + s.val = ((t i + s.val : ℕ) : ZMod p) := fun s => (Nat.cast_add _ _).symm
    have hnd := patchedClass_ncard_and_disjoint (m i) (hm i) p hp hmi_lt (t i : ZMod p) (fun s => by rw [hc]; exact (hgr.1 s).1) (z p i) hz_sp.1
    have hline := patchedClass_affine_line_le (m i) (hm i) p hp hp2 (t i : ZMod p) (fun s => by rw [hc]; exact (hgr.1 s).1) (z p i)
    have hflat : ∀ a b₀ h, L i ≤ ((Finset.sum (Finset.filter (fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h) Finset.univ)
          (fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
            r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.2 ∧ r.1 + r.2 = (a, b₀)).ncard) : ℕ) : ℝ) ∧
        ((Finset.sum (Finset.filter (fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h) Finset.univ)
          (fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
            r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.2 ∧ r.1 + r.2 = (a, b₀)).ncard) : ℕ) : ℝ) ≤ U_b i := by
      intro a b₀ h
      have habs : abs (((Finset.sum (Finset.filter (fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h) Finset.univ)
          (fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
            r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.2 ∧ r.1 + r.2 = (a, b₀)).ncard) : ℕ) : ℝ) - m i) ≤
          8 * Real.sqrt ((m i : ℝ) * Real.log (m i)) + 6 := by
        have hsn := Real.sqrt_nonneg ((m i : ℝ) * Real.log (m i))
        by_cases ha : a = 0
        · subst ha; by_cases hb : b₀ = 0
          · subst hb; linarith [patchedClass_sum_zero_zero_bound (m i) (hm i) p hp (t i : ZMod p)
              (fun s => by rw [hc]; exact (hgr.1 s).1) (fun s s' => by rw [hc, hc]; exact hgr.2.1 s s') (z p i) hz_sp.1 h]
          · linarith [patchedClass_sum_zero_nz_bound (m i) (hm i) (ε i) (hε_bal i) p hp hp2 (t i : ZMod p)
              (fun s => by rw [hc]; exact hgr.1 s) (fun s s' => by rw [hc, hc]; exact hgr.2.1 s s') (z p i) hz_sp.1 hz_sp.2.1 b₀ hb h]
        · exact patchedClass_sum_nz_bound (m i) (hm i) (ε i) (hε_bal i) p hp hp2 hmi_lt (t i : ZMod p)
            (fun s => by rw [hc]; exact hgr.1 s) (fun s s' => by rw [hc, hc]; exact hgr.2.1 s s') (z p i) hz_sp.2.2 a ha b₀ h
      rw [hL i, hU i]; rcases abs_sub_le_iff.mp habs with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have hcol := hMC_sp.2.2 (z p i) hz_sp.1 hz_sp.2.1 hz_sp.2.2
    refine ⟨hnd.1, hnd.2, hline, hflat, by rw [hM_eq]; exact hMC_sp.1, by rw [hM_eq]; exact hMC_sp.2.1, fun a b₀ h => ⟨(hcol a b₀ h).1, ?_⟩⟩
    have hrew : ∀ st : Fin (m i) × Fin (m i),
        (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.2 ∧ r.1 + r.2 = (a, b₀) ∧
          (st.1 = st.2 ∨ ∃ st' : Fin (m i) × Fin (m i), ((st'.1.val + st'.2.val : ℕ) : ZMod (m i)) = h ∧
            ∃ r' : (ZMod p × ZMod p) × (ZMod p × ZMod p), r'.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st'.1 ∧ r'.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st'.2 ∧
              r'.1 + r'.2 = (a, b₀) ∧ r' ≠ r ∧ st'.1 = st.1 ∧
              C p i (r'.1.1 * ZMod.inv p ((t i + st'.1.val : ℕ) : ZMod p)) = C p i (r.1.1 * ZMod.inv p ((t i + st.1.val : ℕ) : ZMod p)))).ncard =
        (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
          r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.2 ∧ r.1 + r.2 = (a, b₀) ∧
          (st.1 = st.2 ∨ ∃ st' : Fin (m i) × Fin (m i), ((st'.1.val + st'.2.val : ℕ) : ZMod (m i)) = h ∧
            ∃ r' : (ZMod p × ZMod p) × (ZMod p × ZMod p), r'.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st'.1 ∧ r'.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st'.2 ∧
              r'.1 + r'.2 = (a, b₀) ∧ r' ≠ r ∧ st'.1 = st.1 ∧
              Classical.choose (Classical.choose_spec (hMC_ex p hok i)) (r'.1.1 * ZMod.inv p ((t i + st'.1.val : ℕ) : ZMod p)) =
              Classical.choose (Classical.choose_spec (hMC_ex p hok i)) (r.1.1 * ZMod.inv p ((t i + st.1.val : ℕ) : ZMod p)))).ncard :=
      fun st => congrArg Set.ncard (by ext r; simp only [Set.mem_ofPred, hC_eq])
    rw [Finset.sum_congr rfl fun st _ => hrew st]; exact (hcol a b₀ h).2

end Erdos66
