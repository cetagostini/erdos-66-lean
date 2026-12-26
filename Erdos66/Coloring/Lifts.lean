module

public import Erdos66.Coloring.QuadraticOrder

/-! # Reduction modulo primes and midpoint-preserving lifts -/

@[expose] public section

namespace Erdos66

/-- Proves the Cauchy–Davenport theorem in ZMod p for every prime p and nonempty finite subsets A,
B: |A + B| ≥ min(p, |A| + |B| - 1). -/
theorem cauchyDavenport_zmod :
    ∀ (p : ℕ), Nat.Prime p → ∀ (A : Finset (ZMod p)), ∀ (B : Finset (ZMod p)), Finset.Nonempty A →
      Finset.Nonempty B → min p (Finset.card A + Finset.card B - (1 : ℕ)) ≤
      Finset.card (Finset.image (fun (xy : Prod (ZMod p) (ZMod p)) =>
      Prod.fst xy + Prod.snd xy) (Finset.product A B)) := by
  intro p hp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  -- Strong induction on the cardinality of B.
  have hstrong : ∀ (m : ℕ), ∀ (A : Finset (ZMod p)), ∀ (B : Finset (ZMod p)),
      Finset.card B = m → Finset.Nonempty A → Finset.Nonempty B →
      min p (Finset.card A + Finset.card B - 1) ≤
        Finset.card (Finset.image (fun (xy : Prod (ZMod p) (ZMod p)) => Prod.fst xy + Prod.snd xy)
          (Finset.product A B)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A B hBcard hA hB
      set AB := Finset.image (fun (xy : Prod (ZMod p) (ZMod p)) => Prod.fst xy + Prod.snd xy)
        (Finset.product A B)
      by_cases hB1 : B.card ≤ 1
      · -- Case |B| = 1: translation of A by the unique element b ∈ B.
        rcases hB with ⟨b, hb⟩
        have hsub : A.image (fun a => a + b) ⊆ AB := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
        have hinj : Function.Injective (fun (a : ZMod p) => a + b) := fun x y hxy => add_right_cancel hxy
        have hle : A.card ≤ AB.card := by
          calc A.card = (A.image (fun a => a + b)).card := (Finset.card_image_of_injective A hinj).symm
            _ ≤ AB.card := Finset.card_le_card hsub
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
        have hBeq1 : B.card = 1 := le_antisymm hB1 hBpos
        have hmin : min p (A.card + B.card - 1) ≤ A.card := by
          rw [hBeq1]; simp
        exact le_trans hmin hle
      · by_cases hAp : p ≤ A.card
        · -- Case |A| = p: A = univ, so A + B = univ.
          have hAuniv : A = Finset.univ := by
            apply Finset.eq_univ_of_card
            have hle : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
            rw [ZMod.card p] at hle
            have heq : A.card = p := le_antisymm hle hAp
            rw [ZMod.card p]; exact heq
          rcases hB with ⟨b, hb⟩
          have hABuniv : AB = Finset.univ := by
            ext x
            simp only [Finset.mem_univ, iff_true]
            refine Finset.mem_image.mpr ⟨(x - b, b), Finset.mem_product.mpr ⟨?_, hb⟩, by ring⟩
            rw [hAuniv]; exact Finset.mem_univ _
          rw [hABuniv, Finset.card_univ, ZMod.card p]
          exact min_le_left p _
        · -- Main case: 2 ≤ |B| and |A| < p. Apply Dyson's e-transform.
          have hBgt1 : 1 < B.card := by omega
          rcases Finset.one_lt_card.mp hBgt1 with ⟨b₁, hb₁, b₂, hb₂, hbne⟩
          let d : ZMod p := b₂ - b₁
          have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hbne)
          -- Show A cannot be closed under adding d ≠ 0.
          have hex_a0 : ∃ (a₀ : ZMod p), a₀ ∈ A ∧ a₀ + d ∉ A := by
            by_contra hclosed
            push Not at hclosed
            rcases hA with ⟨a₁, ha₁⟩
            have hstep : ∀ (k : ℕ), a₁ + (k : ZMod p) * d ∈ A := by
              intro k
              induction k with
              | zero => simpa using ha₁
              | succ k ihk =>
                have hnext := hclosed _ ihk
                have heq : a₁ + (k : ZMod p) * d + d = a₁ + ((k + 1 : ℕ) : ZMod p) * d := by
                  push_cast; ring
                rwa [heq] at hnext
            have hAuniv : A = Finset.univ := by
              ext x
              simp only [Finset.mem_univ, iff_true]
              let k : ℕ := ((x - a₁) * d⁻¹).val
              have hk : (k : ZMod p) = (x - a₁) * d⁻¹ := ZMod.natCast_zmod_val _
              have hx : x = a₁ + (k : ZMod p) * d := by
                rw [hk, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]; ring
              rw [hx]
              exact hstep k
            have hcard : A.card = p := by rw [hAuniv, Finset.card_univ, ZMod.card p]
            omega
          rcases hex_a0 with ⟨a₀, ha₀, ha₀d⟩
          let e : ZMod p := a₀ - b₁
          let A' : Finset (ZMod p) := A ∪ B.image (fun b => b + e)
          let B' : Finset (ZMod p) := B ∩ A.image (fun a => a - e)
          have hb₁_mem : b₁ ∈ B' := by
            refine Finset.mem_inter.mpr ⟨hb₁, Finset.mem_image.mpr ⟨a₀, ha₀, ?_⟩⟩
            simp [e]
          have hb₂_not : b₂ ∉ B' := by
            intro hmem
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hmem).2 with ⟨a, ha, hae⟩
            have heq : a = a₀ + d := by
              have h1 : a = b₂ + e := by
                have := congrArg (fun z => z + e) hae
                simpa [sub_add_cancel] using this
              rw [h1]; simp [e, d]; ring
            rw [heq] at ha
            exact ha₀d ha
          have hB'_sub : B' ⊆ B := Finset.inter_subset_left
          have hB'_ssub : B' ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hB'_sub, fun heq => hb₂_not (heq ▸ hb₂)⟩
          have hB'_lt : B'.card < m := by
            rw [← hBcard]
            exact Finset.card_lt_card hB'_ssub
          -- Cardinality conservation: |A'| + |B'| = |A| + |B|.
          have hcard_sum : A'.card + B'.card = A.card + B.card := by
            have h1 : A'.card + (A ∩ B.image (fun b => b + e)).card =
                A.card + (B.image (fun b => b + e)).card :=
              Finset.card_union_add_card_inter A (B.image (fun b => b + e))
            have himg : (B.image (fun b => b + e)).card = B.card :=
              Finset.card_image_of_injective B (fun x y hxy => add_right_cancel hxy)
            have hinter : (A ∩ B.image (fun b => b + e)).card = B'.card := by
              refine Finset.card_bij (fun x _ => x - e) ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
                rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
                refine Finset.mem_inter.mpr ⟨by simpa using hb, Finset.mem_image.mpr ⟨b + e, hxA, rfl⟩⟩
              · intro x _ y _ hxy
                exact sub_left_inj.mp hxy
              · intro y hy
                rcases Finset.mem_inter.mp hy with ⟨hyB, hyA⟩
                rcases Finset.mem_image.mp hyA with ⟨a, ha, rfl⟩
                refine ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_image.mpr ⟨a - e, hyB, by ring⟩⟩, rfl⟩
            omega
          -- Sumset inclusion: A' + B' ⊆ A + B.
          have hsum_sub :
              Finset.image (fun (xy : Prod (ZMod p) (ZMod p)) => Prod.fst xy + Prod.snd xy)
                (Finset.product A' B') ⊆ AB := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
            rcases Finset.mem_product.mp hxy with ⟨hxA', hyB'⟩
            rcases Finset.mem_inter.mp hyB' with ⟨hyB, hyAe⟩
            rcases Finset.mem_union.mp hxA' with hxA | hxBe
            · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hyB⟩, rfl⟩
            · rcases Finset.mem_image.mp hxBe with ⟨b, hb, rfl⟩
              rcases Finset.mem_image.mp hyAe with ⟨a, ha, rfl⟩
              refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
              ring
          have hA'_ne : A'.Nonempty := ⟨a₀, Finset.mem_union_left _ ha₀⟩
          have hB'_ne : B'.Nonempty := ⟨b₁, hb₁_mem⟩
          have hih := ih B'.card hB'_lt A' B' rfl hA'_ne hB'_ne
          rw [hcard_sum] at hih
          exact le_trans hih (Finset.card_le_card hsum_sub)
  intro A B hA hB
  exact hstrong B.card A B rfl hA hB

/-- The modular reduction map from (Fin b → Bool) → ℤ to ZMod p evaluating each basis element e_I at
the product of square roots r i over I. -/
noncomputable def mqReduce :
    ∀ (b : ℕ), ∀ (p : ℕ), (Fin b → ZMod p) → ((Fin b → Bool) → ℤ) → ZMod p :=
  fun (b : ℕ) (p : ℕ) (r : Fin b → ZMod p) (α : (Fin b → Bool) → ℤ) =>
      Finset.sum (Finset.univ : Finset (Fin b → Bool))
        (fun (I : Fin b → Bool) =>
          (α I : ZMod p) *
            Finset.prod (Finset.univ : Finset (Fin b)) (fun (i : Fin b) => cond (I i) (r i) (1 : ZMod p)))

/-- The integer squared Euclidean norm ∑_I (u I)^2 of a coordinate vector u : (Fin b → Bool) → ℤ. -/
noncomputable def mqSqNorm : ∀ (b : ℕ), ((Fin b → Bool) → ℤ) → ℤ :=
  fun (b : ℕ) (u : (Fin b → Bool) → ℤ) =>
      Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun (I : Fin b → Bool) => (u I) ^ (2 : ℕ))

/-- The strict lexicographic order on (Fin b → Bool) → ℤ induced by the binary mask indexing mqToIdx. -/
noncomputable def mqLexLt : ∀ (b : ℕ), ((Fin b → Bool) → ℤ) → ((Fin b → Bool) → ℤ) → Prop :=
  fun (b : ℕ) (u : (Fin b → Bool) → ℤ) (v : (Fin b → Bool) → ℤ) =>
      ∃ (I : Fin b → Bool), u I < v I ∧
        (∀ (J : Fin b → Bool), mqToIdx b J < mqToIdx b I → u J = v J)

/-- Bounds the sup-norm of mqMul b n α h by (∑_I |α I|) * (∏_i n i) times the sup-norm of h. -/
theorem mqMul_infNorm_bound :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → ∀ (α : (Fin b → Bool) → ℤ),
      ∀ (h : (Fin b → Bool) → ℤ), ∀ (B : ℝ), (0 : ℝ) ≤ B → (∀ (I : Fin b →
      Bool), abs ((h I : ℤ) : ℝ) ≤ B) → ∀ (K : Fin b → Bool), abs ((mqMul b n α h K : ℤ) : ℝ) ≤
      ((Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun (I : Fin b →
      Bool) => Int.natAbs (α I)) * Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) * B := by
  intro b n hn_pos α h B hB hh K
  have hw_bound : ∀ (I J : Fin b → Bool),
      (0 : ℝ) ≤ ((mqWeight b n I J : ℤ) : ℝ) ∧
        ((mqWeight b n I J : ℤ) : ℝ) ≤ ((Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) := by
    intro I J
    have hnat_le :
        Finset.prod (Finset.univ : Finset (Fin b)) (fun i => cond (Bool.and (I i) (J i)) (n i) (1 : ℕ)) ≤
          Finset.prod (Finset.univ : Finset (Fin b)) n := by
      refine Finset.prod_le_prod (fun i _ => ?_)
      cases Bool.and (I i) (J i)
      · exact hn_pos i
      · exact le_refl (n i)
    have hcast : ((mqWeight b n I J : ℤ) : ℝ) =
        ((Finset.prod (Finset.univ : Finset (Fin b))
          (fun i => cond (Bool.and (I i) (J i)) (n i) (1 : ℕ)) : ℕ) : ℝ) := by
      unfold mqWeight
      push_cast
      refine Finset.prod_congr rfl (fun i _ => ?_)
      cases Bool.and (I i) (J i) <;> simp
    rw [hcast]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hnat_le⟩
  have hcast_sum :
      ((mqMul b n α h K : ℤ) : ℝ) =
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => ((α I : ℤ) : ℝ) * ((h (mqXor b I K) : ℤ) : ℝ) *
            ((mqWeight b n I (mqXor b I K) : ℤ) : ℝ)) := by
    unfold mqMul
    push_cast
    rfl
  rw [hcast_sum]
  calc abs (Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => ((α I : ℤ) : ℝ) * ((h (mqXor b I K) : ℤ) : ℝ) *
            ((mqWeight b n I (mqXor b I K) : ℤ) : ℝ)))
      ≤ Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => abs (((α I : ℤ) : ℝ) * ((h (mqXor b I K) : ℤ) : ℝ) *
            ((mqWeight b n I (mqXor b I K) : ℤ) : ℝ))) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => ((Int.natAbs (α I) : ℕ) : ℝ) * B *
            ((Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum (fun I _ => ?_)
        rw [abs_mul, abs_mul]
        have hαI : abs ((α I : ℤ) : ℝ) = ((Int.natAbs (α I) : ℕ) : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hw := hw_bound I (mqXor b I K)
        rw [hαI, abs_of_nonneg hw.1]
        have h1 : ((Int.natAbs (α I) : ℕ) : ℝ) * abs ((h (mqXor b I K) : ℤ) : ℝ) ≤
            ((Int.natAbs (α I) : ℕ) : ℝ) * B :=
          mul_le_mul_of_nonneg_left (hh (mqXor b I K)) (Nat.cast_nonneg _)
        exact mul_le_mul h1 hw.2 hw.1 (mul_nonneg (Nat.cast_nonneg _) hB)
    _ = ((Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => Int.natAbs (α I)) *
            Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]
        ring

/-- Proves that mqLexLt is an irreflexive, transitive, trichotomous, and translation-invariant
strict linear order on (Fin b → Bool) → ℤ. -/
theorem mqLexLt_props :
    ∀ (b : ℕ), (∀ (u : (Fin b → Bool) → ℤ), ¬ mqLexLt b u u) ∧ (∀ (u : (Fin b → Bool) → ℤ),
      ∀ (v : (Fin b → Bool) → ℤ), ∀ (w : (Fin b → Bool) → ℤ), mqLexLt b u v → mqLexLt b v w →
      mqLexLt b u w) ∧ (∀ (u : (Fin b → Bool) → ℤ), ∀ (v : (Fin b → Bool) → ℤ), u ≠ v → mqLexLt b u v ∨
      mqLexLt b v u) ∧ (∀ (u : (Fin b → Bool) → ℤ), ∀ (v : (Fin b → Bool) → ℤ), ∀ (d : (Fin b → Bool) →
      ℤ), mqLexLt b u v ↔ mqLexLt b (fun (I : Fin b → Bool) => u I + d I) (fun (I : Fin b →
      Bool) => v I + d I)) := by
  intro b
  have hidx := mqIdx_bijection b
  have hidx_inj : ∀ (I J : Fin b → Bool), mqToIdx b I = mqToIdx b J → I = J := by
    intro I J hij
    have := congrArg (mqFromIdx b) hij
    rwa [hidx.2.1 I, hidx.2.1 J] at this
  have hirrefl : ∀ (u : (Fin b → Bool) → ℤ), ¬ mqLexLt b u u := by
    intro u ⟨I, hlt, _⟩
    exact lt_irrefl (u I) hlt
  have htrans : ∀ (u v w : (Fin b → Bool) → ℤ),
      mqLexLt b u v → mqLexLt b v w → mqLexLt b u w := by
    intro u v w ⟨I₁, hlt₁, heq₁⟩ ⟨I₂, hlt₂, heq₂⟩
    rcases lt_trichotomy (mqToIdx b I₁) (mqToIdx b I₂) with h12 | h12 | h12
    · refine ⟨I₁, ?_, fun J hJ => (heq₁ J hJ).trans (heq₂ J (lt_trans hJ h12))⟩
      rw [← heq₂ I₁ h12]; exact hlt₁
    · have hIeq : I₁ = I₂ := hidx_inj I₁ I₂ h12
      subst hIeq
      exact ⟨I₁, lt_trans hlt₁ hlt₂, fun J hJ => (heq₁ J hJ).trans (heq₂ J hJ)⟩
    · refine ⟨I₂, ?_, fun J hJ => (heq₁ J (lt_trans hJ h12)).trans (heq₂ J hJ)⟩
      rw [heq₁ I₂ h12]; exact hlt₂
  have htrich : ∀ (u v : (Fin b → Bool) → ℤ), u ≠ v → mqLexLt b u v ∨ mqLexLt b v u := by
    intro u v huv
    let S : Finset (Fin b → Bool) := Finset.filter (fun I => u I ≠ v I) Finset.univ
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply huv
      funext I
      by_contra hne
      have hmem : I ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty I hmem
    rcases Finset.exists_min_image S (mqToIdx b) hSne with ⟨I₀, hI₀S, hI₀min⟩
    have hI₀ne : u I₀ ≠ v I₀ := (Finset.mem_filter.mp hI₀S).2
    have hbefore : ∀ (J : Fin b → Bool), mqToIdx b J < mqToIdx b I₀ → u J = v J := by
      intro J hJlt
      by_contra hJne
      have hJmem : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJne⟩
      have hle := hI₀min J hJmem
      omega
    rcases lt_or_gt_of_ne hI₀ne with hlt | hgt
    · exact Or.inl ⟨I₀, hlt, hbefore⟩
    · exact Or.inr ⟨I₀, hgt, fun J hJ => (hbefore J hJ).symm⟩
  have hshift : ∀ (u v d : (Fin b → Bool) → ℤ),
      mqLexLt b u v ↔
        mqLexLt b (fun I => u I + d I) (fun I => v I + d I) := by
    intro u v d
    constructor
    · rintro ⟨I, hlt, heq⟩
      exact ⟨I, by linarith, fun J hJ => by dsimp only; rw [heq J hJ]⟩
    · rintro ⟨I, hlt, heq⟩
      refine ⟨I, by linarith, fun J hJ => ?_⟩
      have hJeq := heq J hJ
      linarith
  exact ⟨hirrefl, htrans, htrich, hshift⟩

/-- For any prime ℓ ≡ 1 (mod 8 ∏ n_i), shows ℓ ≠ 2, constructs nonzero square roots rℓ of n modulo ℓ
via quadratic reciprocity, and proves by Walsh–Hadamard inversion that the joint kernel of all 2^b
conjugate reductions modulo ℓ equals ℓ R. -/
theorem mqSplitPrime_roots_and_walshHadamard :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → ∀ (ℓ : ℕ), Nat.Prime ℓ →
      Nat.ModEq ((8 : ℕ) * Finset.prod (Finset.univ : Finset (Fin b)) n) ℓ (1 : ℕ) → ℓ ≠ (2 : ℕ) ∧
      ∃ (rℓ : Fin b → ZMod ℓ), (∀ (i : Fin b), rℓ i ≠ (0 : ZMod ℓ) ∧ rℓ i ^ (2 : ℕ) = (n i : ZMod ℓ)) ∧
      (∀ (α : (Fin b → Bool) → ℤ), (∀ (σ : Fin b → Bool), mqReduce b ℓ rℓ (mqTau b σ α) =
      (0 : ZMod ℓ)) ↔ (∀ (I : Fin b → Bool), ∃ (q : ℤ), α I = (ℓ : ℤ) * q)) := by
  intro b n hn_pos ℓ hℓ hmod
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hmod8 : Nat.ModEq 8 ℓ 1 :=
    hmod.of_dvd (dvd_mul_right 8 (Finset.prod (Finset.univ : Finset (Fin b)) n))
  have hℓmod8 : ℓ % 8 = 1 := by simpa [Nat.ModEq] using hmod8
  have hℓne2 : ℓ ≠ 2 := by omega
  have hℓodd : Odd ℓ := by
    rw [Nat.odd_iff]; omega
  have hℓdiv2_even : Even (ℓ / 2) := by
    refine ⟨ℓ / 4, ?_⟩
    omega
  -- Construct a nonzero square root rℓ i of (n i : ZMod ℓ) for each i : Fin b.
  have hex_root : ∀ (i : Fin b), ∃ (x : ZMod ℓ), x ≠ (0 : ZMod ℓ) ∧ x ^ 2 = (n i : ZMod ℓ) := by
    intro i
    have hni_pos : 0 < n i := hn_pos i
    have hni_ne : n i ≠ 0 := Nat.ne_of_gt hni_pos
    have hni_dvd_prod : n i ∣ Finset.prod (Finset.univ : Finset (Fin b)) n :=
      Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    have hni_dvd_Q : n i ∣ 8 * Finset.prod (Finset.univ : Finset (Fin b)) n :=
      dvd_mul_of_dvd_right hni_dvd_prod 8
    have hmod_ni : Nat.ModEq (n i) ℓ 1 := hmod.of_dvd hni_dvd_Q
    -- First show (n i : ZMod ℓ) ≠ 0 because n i ∣ ℓ - 1.
    have hni_dvd_pred : n i ∣ ℓ - 1 := by
      have hge1 : 1 ≤ ℓ := le_trans (by decide : 1 ≤ 2) hℓ.two_le
      have h1 : Nat.ModEq (n i) (ℓ - 1 + 1) 1 := by rwa [Nat.sub_add_cancel hge1]
      exact (Nat.modEq_iff_dvd' hge1).mp hmod_ni.symm
    have hni_cast_ne : (n i : ZMod ℓ) ≠ 0 := by
      intro hzero
      have hℓdvd : ℓ ∣ n i := (ZMod.natCast_eq_zero_iff (n i) ℓ).mp hzero
      have hℓdvd_pred : ℓ ∣ ℓ - 1 := dvd_trans hℓdvd hni_dvd_pred
      have hge2 : 2 ≤ ℓ := hℓ.two_le
      have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd (by omega) hℓdvd_pred
      omega
    -- Factor n i = 2 ^ e * m with m odd and m ∣ n i.
    set e : ℕ := (n i).factorization 2
    set m : ℕ := n i / 2 ^ e
    have hfact : 2 ^ e * m = n i := Nat.ordProj_mul_ordCompl_eq_self (n i) 2
    have hm_dvd_ni : m ∣ n i := ⟨2 ^ e, by linarith⟩
    have hm_odd : Odd m := by
      have hcop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hni_ne
      rw [Nat.odd_iff]
      have hnot2 : ¬ (2 ∣ m) := by
        intro h2
        have h1 : 2 ∣ Nat.gcd 2 m := Nat.dvd_gcd (dvd_refl 2) h2
        rw [hcop.gcd_eq_one] at h1
        omega
      omega
    have hm_cast_ne : ((m : ℤ) : ZMod ℓ) ≠ 0 := by
      intro hm0
      apply hni_cast_ne
      rw [← hfact, Nat.cast_mul]
      have hm0' : (m : ZMod ℓ) = 0 := by simpa using hm0
      rw [hm0', mul_zero]
    -- Show IsSquare (2 ^ e : ZMod ℓ) via ℓ % 8 = 1.
    have hsq2 : IsSquare (2 : ZMod ℓ) := (ZMod.exists_sq_eq_two_iff hℓne2).mpr (Or.inl hℓmod8)
    have hsq2e : IsSquare ((2 ^ e : ℕ) : ZMod ℓ) := by
      rcases hsq2 with ⟨u, hu⟩
      refine ⟨u ^ e, ?_⟩
      push_cast
      rw [← mul_pow, ← hu]
    -- Show IsSquare (m : ZMod ℓ) via Jacobi quadratic reciprocity.
    have hleg_m : legendreSym ℓ (m : ℤ) = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      rw [jacobiSym.quadratic_reciprocity hm_odd hℓodd]
      have hsign1 : (-(1 : ℤ)) ^ (m / 2 * (ℓ / 2)) = 1 := by
        rcases hℓdiv2_even with ⟨t, ht⟩
        have hmul_even : Even (m / 2 * (ℓ / 2)) := ⟨m / 2 * t, by rw [ht]; ring⟩
        exact hmul_even.neg_one_pow
      rw [hsign1, one_mul]
      have hmod_m : Nat.ModEq m ℓ 1 := hmod_ni.of_dvd hm_dvd_ni
      have hmod_int : (ℓ : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
        have hnat : ℓ % m = 1 % m := hmod_m
        exact_mod_cast hnat
      rw [jacobiSym.mod_left (ℓ : ℤ) m, hmod_int, ← jacobiSym.mod_left (1 : ℤ) m,
        jacobiSym.one_left m]
    have hsqm : IsSquare ((m : ℕ) : ZMod ℓ) := by
      have h1 := (legendreSym.eq_one_iff ℓ hm_cast_ne).mp hleg_m
      simpa using h1
    rcases hsq2e with ⟨u, hu⟩
    rcases hsqm with ⟨v, hv⟩
    refine ⟨u * v, ?_, ?_⟩
    · intro huv0
      apply hni_cast_ne
      rw [← hfact, Nat.cast_mul, hu, hv]
      have : (u * u) * (v * v) = (u * v) * (u * v) := by ring
      rw [this, huv0, mul_zero]
    · rw [← hfact, Nat.cast_mul, hu, hv]; ring
  choose rℓ hrℓ using hex_root
  refine ⟨hℓne2, rℓ, hrℓ, ?_⟩
  intro α
  constructor
  · -- (→) Walsh-Hadamard inversion.
    intro hzero J
    have htau := mqTau_props b ℓ
    -- First establish sign orthogonality: ∑ σ, mqSign b σ K = (2 ^ b if K = ∅ else 0).
    have hortho : ∀ (K : Fin b → Bool),
        Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun σ => mqSign b σ K) =
          if K = mqEmpty b then (2 : ℤ) ^ b else (0 : ℤ) := by
      intro K
      have hprod_sum :
          Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun σ => mqSign b σ K) =
            Finset.prod (Finset.univ : Finset (Fin b))
              (fun i => Finset.sum (Finset.univ : Finset Bool)
                (fun c => cond (K i) (boolSign c) (1 : ℤ))) := by
        unfold mqSign
        exact (Fintype.prod_sum (fun (i : Fin b) (c : Bool) => cond (K i) (boolSign c) (1 : ℤ))).symm
      rw [hprod_sum]
      have hfactor : ∀ (i : Fin b),
          Finset.sum (Finset.univ : Finset Bool) (fun c => cond (K i) (boolSign c) (1 : ℤ)) =
            cond (K i) (0 : ℤ) (2 : ℤ) := by
        intro i
        rw [Fintype.sum_bool]
        cases K i <;> simp [boolSign]
      simp_rw [hfactor]
      by_cases hK : K = mqEmpty b
      · simp only [hK, ↓reduceIte, mqEmpty, Bool.cond_false, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · simp only [hK, ↓reduceIte]
        have hex : ∃ (i₀ : Fin b), K i₀ = Bool.true := by
          by_contra hnone
          push Not at hnone
          apply hK
          funext i
          cases hKi : K i
          · rfl
          · exfalso; exact hnone i hKi
        rcases hex with ⟨i₀, hi₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [hi₀]
    -- Multiply mqReduce b ℓ rℓ (mqTau b σ α) = 0 by (mqSign b σ J : ZMod ℓ) and sum over σ.
    let sProd : (Fin b → Bool) → ZMod ℓ := fun I =>
      Finset.prod (Finset.univ : Finset (Fin b)) (fun i => cond (I i) (rℓ i) (1 : ZMod ℓ))
    have hsum0 :
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun σ => (mqSign b σ J : ZMod ℓ) * mqReduce b ℓ rℓ (mqTau b σ α)) = 0 := by
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      rw [hzero σ, mul_zero]
    have hsum_eval :
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun σ => (mqSign b σ J : ZMod ℓ) * mqReduce b ℓ rℓ (mqTau b σ α)) =
        (α J : ZMod ℓ) * sProd J * ((2 : ZMod ℓ) ^ b) := by
      have hexpand :
          Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun σ => (mqSign b σ J : ZMod ℓ) * mqReduce b ℓ rℓ (mqTau b σ α)) =
          Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => (α I : ZMod ℓ) * sProd I *
              ((Finset.sum (Finset.univ : Finset (Fin b → Bool))
                (fun σ => mqSign b σ (mqXor b I J)) : ℤ) : ZMod ℓ)) := by
        unfold mqReduce mqTau
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        have hs : mqSign b σ J * mqSign b σ I = mqSign b σ (mqXor b I J) := by
          rw [mul_comm, htau.2.1 σ I J]
        have hs_cast : (mqSign b σ J : ZMod ℓ) * (mqSign b σ I : ZMod ℓ) =
            (mqSign b σ (mqXor b I J) : ZMod ℓ) := by
          rw [← Int.cast_mul, hs]
        change (mqSign b σ J : ZMod ℓ) * ((mqSign b σ I : ZMod ℓ) * (α I : ZMod ℓ) * sProd I) =
          (α I : ZMod ℓ) * sProd I * (mqSign b σ (mqXor b I J) : ZMod ℓ)
        rw [← hs_cast]
        ring
      rw [hexpand]
      rw [Finset.sum_eq_single J]
      · have hJJ : mqXor b J J = mqEmpty b := by funext i; exact Bool.xor_self (J i)
        rw [hJJ, hortho (mqEmpty b)]
        simp only [↓reduceIte]
        push_cast; ring
      · intro I _ hIne
        have hIJ : mqXor b I J ≠ mqEmpty b := by
          intro heq
          apply hIne
          funext i
          have hi := congrFun heq i
          simp only [mqXor, mqEmpty] at hi
          cases hIi : I i <;> cases hJi : J i <;> simp [hIi, hJi] at hi ⊢
        rw [hortho (mqXor b I J)]
        simp [hIJ]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hprod_eq0 : (α J : ZMod ℓ) * sProd J * ((2 : ZMod ℓ) ^ b) = 0 :=
      hsum_eval.symm.trans hsum0
    have h2ne : (2 : ZMod ℓ) ≠ 0 := zmod_two_ne_zero_of_odd_prime ℓ hℓ hℓne2
    have h2pow_ne : (2 : ZMod ℓ) ^ b ≠ 0 := pow_ne_zero b h2ne
    have hsJ_ne : sProd J ≠ 0 := by
      unfold sProd
      rw [Finset.prod_ne_zero_iff]
      intro i _
      cases J i
      · simp
      · exact (hrℓ i).1
    have hαJ0 : (α J : ZMod ℓ) = 0 := by
      rcases mul_eq_zero.mp hprod_eq0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hα | hs
        · exact hα
        · exact False.elim (hsJ_ne hs)
      · exact False.elim (h2pow_ne h2)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (α J) ℓ).mp hαJ0
  · -- (←) If every coordinate is divisible by ℓ, every reduction vanishes.
    intro hdvd σ
    unfold mqReduce mqTau
    refine Finset.sum_eq_zero (fun I _ => ?_)
    rcases hdvd I with ⟨q, hq⟩
    have hI0 : (α I : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (α I) ℓ).mpr ⟨q, hq⟩
    rw [Int.cast_mul, hI0, mul_zero, zero_mul]

/-- Proves that mqReduce is a ring homomorphism into ZMod p whenever r i ^ 2 = n i in ZMod p,
expresses mqNorm modulo p as the product of conjugate reductions, and deduces p ∣ mqNorm b n α on
ker(mqReduce). -/
theorem mqReduce_hom_and_norm_dvd :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), ∀ (p : ℕ), Nat.Prime p → ∀ (r : Fin b →
      ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) →
      mqReduce b p r (mqOne b) = (1 : ZMod p) ∧ (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) →
      ℤ), mqReduce b p r (fun (I : Fin b → Bool) => α I + β I) = mqReduce b p r α + mqReduce b p r β) ∧
      (∀ (c : ℤ), ∀ (α : (Fin b → Bool) → ℤ), mqReduce b p r (fun (I : Fin b →
      Bool) => c * α I) = (c : ZMod p) * mqReduce b p r α) ∧ (∀ (α : (Fin b → Bool) → ℤ),
      ∀ (β : (Fin b → Bool) → ℤ), mqReduce b p r (mqMul b n α β) =
      mqReduce b p r α * mqReduce b p r β) ∧ (∀ (α : (Fin b → Bool) →
      ℤ), (mqNorm b n α : ZMod p) = Finset.prod (Finset.univ : Finset (Fin b → Bool)) (fun (σ : Fin b →
      Bool) => mqReduce b p r (mqTau b σ α))) ∧ (∀ (α : (Fin b → Bool) →
      ℤ), mqReduce b p r α = (0 : ZMod p) → ∃ (q : ℤ), mqNorm b n α = (p : ℤ) * q) := by
  intro b n p _hp r hr
  have hring := mqMul_ring_laws b n
  have htau := mqTau_props b n
  have hidx := mqIdx_bijection b
  have hnorm := mqNormElem_scalar_and_mult b n
  let rProd : (Fin b → Bool) → ZMod p := fun I =>
    Finset.prod (Finset.univ : Finset (Fin b)) (fun i => cond (I i) (r i) (1 : ZMod p))
  have hrProd_empty : rProd (mqEmpty b) = 1 := by
    simp [rProd, mqEmpty]
  have hrProd_mul : ∀ (I J : Fin b → Bool),
      rProd I * rProd J = (mqWeight b n I J : ZMod p) * rProd (mqXor b I J) := by
    intro I J
    unfold rProd mqWeight mqXor
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases I i <;> cases J i <;> simp [← sq, hr i]
  have hone : mqReduce b p r (mqOne b) = 1 := by
    unfold mqReduce
    rw [Finset.sum_eq_single (mqEmpty b)]
    · rw [hring.1.1]; simpa [rProd] using hrProd_empty
    · intro I _ hIne; rw [hring.1.2 I hIne]; simp
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hadd : ∀ (α β : (Fin b → Bool) → ℤ),
      mqReduce b p r (fun I => α I + β I) = mqReduce b p r α + mqReduce b p r β := by
    intro α β
    unfold mqReduce
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    push_cast; ring
  have hsmul : ∀ (c : ℤ), ∀ (α : (Fin b → Bool) → ℤ),
      mqReduce b p r (fun I => c * α I) = (c : ZMod p) * mqReduce b p r α := by
    intro c α
    unfold mqReduce
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    push_cast; ring
  have hmul : ∀ (α β : (Fin b → Bool) → ℤ),
      mqReduce b p r (mqMul b n α β) = mqReduce b p r α * mqReduce b p r β := by
    intro α β
    unfold mqReduce mqMul
    rw [Finset.sum_mul_sum]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    let eI : (Fin b → Bool) ≃ (Fin b → Bool) :=
      { toFun := fun J => mqXor b I J
        invFun := fun K => mqXor b I K
        left_inv := fun J => by funext i; simp only [mqXor]; cases I i <;> cases J i <;> rfl
        right_inv := fun K => by funext i; simp only [mqXor]; cases I i <;> cases K i <;> rfl }
    rw [← Equiv.sum_comp eI]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    have h1 : mqXor b I (mqXor b I J) = J := by
      funext i; simp only [mqXor]; cases I i <;> cases J i <;> rfl
    simp only [eI, Equiv.coe_fn_mk, h1]
    have hrm := hrProd_mul I J
    change ((α I : ZMod p) * (β J : ZMod p) * (mqWeight b n I J : ZMod p)) * rProd (mqXor b I J) =
      ((α I : ZMod p) * rProd I) * ((β J : ZMod p) * rProd J)
    calc ((α I : ZMod p) * (β J : ZMod p) * (mqWeight b n I J : ZMod p)) * rProd (mqXor b I J)
        = (α I : ZMod p) * (β J : ZMod p) * ((mqWeight b n I J : ZMod p) * rProd (mqXor b I J)) := by ring
      _ = (α I : ZMod p) * (β J : ZMod p) * (rProd I * rProd J) := by rw [← hrm]
      _ = ((α I : ZMod p) * rProd I) * ((β J : ZMod p) * rProd J) := by ring
  have hnorm_prod : ∀ (α : (Fin b → Bool) → ℤ),
      (mqNorm b n α : ZMod p) =
        Finset.prod (Finset.univ : Finset (Fin b → Bool))
          (fun σ => mqReduce b p r (mqTau b σ α)) := by
    intro α
    have h1 : mqReduce b p r (mqNormElem b n α) = (mqNorm b n α : ZMod p) := by
      rw [hnorm.2.1 α, hsmul, hone, mul_one]
    rw [← h1]
    unfold mqNormElem
    have hhom : ∀ (l : List ((Fin b → Bool) → ℤ)) (init : (Fin b → Bool) → ℤ),
        mqReduce b p r (List.foldl (mqMul b n) init l) =
          mqReduce b p r init * (List.map (mqReduce b p r) l).prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih, hmul, mul_assoc]
    rw [hhom, hone, one_mul, List.map_map]
    have hlist_fin :
        (List.map (mqReduce b p r ∘ fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) α)
          (List.finRange (2 ^ b))).prod =
        Finset.prod (Finset.univ : Finset (Fin (2 ^ b)))
          (fun m => mqReduce b p r (mqTau b (mqFromIdx b m.val) α)) := by
      rw [Fin.univ_def]
      rfl
    rw [hlist_fin]
    let e : Fin (2 ^ b) ≃ (Fin b → Bool) :=
      { toFun := fun m => mqFromIdx b m.val
        invFun := fun σ => Fin.mk (mqToIdx b σ) (hidx.1 σ)
        left_inv := fun m => by ext; exact hidx.2.2 m.val m.isLt
        right_inv := fun σ => hidx.2.1 σ }
    exact Fintype.prod_equiv e _ _ (fun m => rfl)
  have hdvd : ∀ (α : (Fin b → Bool) → ℤ),
      mqReduce b p r α = 0 → ∃ (q : ℤ), mqNorm b n α = (p : ℤ) * q := by
    intro α hα
    have hz : (mqNorm b n α : ZMod p) = 0 := by
      rw [hnorm_prod α]
      refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => Bool.true)) ?_
      rw [htau.2.2.2.2.2.2.1 α, hα]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (mqNorm b n α) p).mp hz
  exact ⟨hone, hadd, hsmul, hmul, hnorm_prod, hdvd⟩

/-- Proves the shortest-vector lower bound on ker(mqReduce) \ {0}: every nonzero kernel element has
some coordinate of absolute value at least (1 / mqRealConst b n) * p^(1 / 2^b). -/
theorem mqReduce_shortest_vector :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (p : ℕ), Nat.Prime p → ∀ (r : Fin b → ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) →
      ∀ (α : (Fin b → Bool) → ℤ), (∃ (I : Fin b → Bool), α I ≠ (0 : ℤ)) →
      mqReduce b p r α = (0 : ZMod p) → ∃ (I : Fin b → Bool),
      ((1 : ℝ) / mqRealConst b n) * Real.rpow (p : ℝ) ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) ≤
      abs ((α I : ℤ) : ℝ) := by
  intro b n hn_pos hn_indep p hp r hr α hα_nz hker
  have hreal := mqRealEmbed_props b n
  have hred := mqReduce_hom_and_norm_dvd b n p hp r hr
  have hnorm_nz : mqNorm b n α ≠ 0 := mqNorm_ne_zero b n hn_pos hn_indep α hα_nz
  rcases hred.2.2.2.2.2 α hker with ⟨q, hq⟩
  have hq_nz : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hnorm_nz hq
  have hp_le_norm : (p : ℝ) ≤ abs ((mqNorm b n α : ℤ) : ℝ) := by
    have hq_abs : (1 : ℤ) ≤ abs q := Int.one_le_abs hq_nz
    have hq_abs_r : (1 : ℝ) ≤ abs ((q : ℤ) : ℝ) := by exact_mod_cast hq_abs
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [hq, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg hp_nonneg]
    nlinarith
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin b → Bool))
      (fun I => abs ((α I : ℤ) : ℝ)) Finset.univ_nonempty with ⟨Istar, _, hIstar_max⟩
  set B : ℝ := abs ((α Istar : ℤ) : ℝ)
  have hB_nonneg : (0 : ℝ) ≤ B := abs_nonneg _
  have hC0_ge1 : (1 : ℝ) ≤ mqRealConst b n := hreal.2.2.2.2.2.1
  have hC0_pos : (0 : ℝ) < mqRealConst b n := by linarith
  have hnorm_le : abs ((mqNorm b n α : ℤ) : ℝ) ≤ (mqRealConst b n * B) ^ (2 ^ b) :=
    hreal.2.2.2.2.2.2 α B hB_nonneg (fun I => hIstar_max I (Finset.mem_univ I))
  have hp_le_pow : (p : ℝ) ≤ (mqRealConst b n * B) ^ (2 ^ b) := le_trans hp_le_norm hnorm_le
  have hD_pos : (0 : ℝ) < (((2 : ℕ) ^ b : ℕ) : ℝ) := by positivity
  have hD_ne : (((2 : ℕ) ^ b : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ) := by positivity
  have hrpow_le :
      Real.rpow (p : ℝ) ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) ≤ mqRealConst b n * B := by
    have h1 : (p : ℝ) ^ ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) ≤
        ((mqRealConst b n * B) ^ (2 ^ b)) ^ ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_pow hexp_nonneg
    have h2 :
        ((mqRealConst b n * B) ^ (2 ^ b)) ^ ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) =
          mqRealConst b n * B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (le_of_lt hC0_pos) hB_nonneg)]
      have hmul1 : (((2 : ℕ) ^ b : ℕ) : ℝ) * ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel hD_ne
      rw [hmul1, Real.rpow_one]
    exact le_trans h1 (le_of_eq h2)
  refine ⟨Istar, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hC0_pos]
  exact hrpow_le

/-- Shows that mqReduce is injective on the integer box [0, T)^{2^b} whenever T ≥ 1 and T - 1 < (1 /
mqRealConst b n) * p^(1 / 2^b). -/
theorem mqReduce_box_injective :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (p : ℕ), Nat.Prime p → ∀ (r : Fin b → ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) →
      ∀ (T : ℕ), (1 : ℕ) ≤ T → ((T - (1 : ℕ) : ℕ) : ℝ) < ((1 : ℝ) / mqRealConst b n) * Real.rpow (p : ℝ)
      ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) → ∀ (u : (Fin b → Bool) → ℤ), ∀ (v : (Fin b → Bool) →
      ℤ), (∀ (I : Fin b → Bool), (0 : ℤ) ≤ u I ∧ u I < (T : ℤ)) → (∀ (I : Fin b → Bool), (0 : ℤ) ≤ v I ∧
      v I < (T : ℤ)) → mqReduce b p r u = mqReduce b p r v → u = v := by
  intro b n hn_pos hn_indep p hp r hr T hT hTlt u v hu hv hφ
  by_contra hne
  have hex : ∃ (I : Fin b → Bool), u I - v I ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext I
    have hI := hall I
    omega
  let α : (Fin b → Bool) → ℤ := fun I => u I - v I
  have hred := mqReduce_hom_and_norm_dvd b n p hp r hr
  have hker : mqReduce b p r α = 0 := by
    have h1 : α = fun I => u I + (-1 : ℤ) * v I := by funext I; simp [α]; ring
    rw [h1, hred.2.1, hred.2.2.1, hφ]
    ring
  rcases mqReduce_shortest_vector b n hn_pos hn_indep p hp r hr α hex hker with ⟨Istar, hIstar⟩
  have hcoord : abs ((α Istar : ℤ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by
    have h1 := hu Istar
    have h2 := hv Istar
    have hint : abs (α Istar) ≤ ((T - 1 : ℕ) : ℤ) := by
      rw [abs_le]
      simp only [α]
      omega
    exact_mod_cast hint
  linarith

/-- Combines box-injectivity with iterated Cauchy–Davenport covering to show that every residue x in
ZMod p has a lift u in R of Euclidean norm at most 3 √(2^b) (mqRealConst b n)^(2^b - 1) p^(1 / 2^b).
-/
theorem mqReduce_covering_lift_exists :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (p : ℕ), Nat.Prime p → ∀ (r : Fin b → ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) →
      ∀ (x : ZMod p), ∃ (u : (Fin b → Bool) → ℤ), mqReduce b p r u = x ∧
      Real.sqrt (Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun (I : Fin b →
      Bool) => ((u I : ℤ) : ℝ) ^ (2 : ℕ))) ≤ ((3 : ℝ) * Real.sqrt (((2 : ℕ) ^ b : ℕ) : ℝ) *
      (mqRealConst b n) ^ ((2 : ℕ) ^ b - (1 : ℕ))) * Real.rpow (p : ℝ) ((1 : ℝ) /
      (((2 : ℕ) ^ b : ℕ) : ℝ)) := by
  intro b n hn_pos hn_indep p hp r hr x
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hreal := mqRealEmbed_props b n
  have hred := mqReduce_hom_and_norm_dvd b n p hp r hr
  have hring := mqMul_ring_laws b n
  set D : ℕ := 2 ^ b
  have hD_ge1 : 1 ≤ D := Nat.one_le_two_pow
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  set C₀ : ℝ := mqRealConst b n
  have hC0_ge1 : (1 : ℝ) ≤ C₀ := hreal.2.2.2.2.2.1
  have hC0_pos : (0 : ℝ) < C₀ := by linarith
  set pRoot : ℝ := Real.rpow (p : ℝ) ((1 : ℝ) / (D : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpRoot_pos : (0 : ℝ) < pRoot := Real.rpow_pos_of_pos hp_pos _
  have hpRoot_pow : pRoot ^ D = (p : ℝ) := by
    change ((p : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ D = (p : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    have h1 : ((1 : ℝ) / (D : ℝ)) * (D : ℝ) = 1 := one_div_mul_cancel hD_ne
    rw [h1, Real.rpow_one]
  set c₁ : ℝ := (1 : ℝ) / C₀
  have hc1_pos : (0 : ℝ) < c₁ := by positivity
  set T : ℕ := Nat.ceil (c₁ * pRoot)
  have hT_pos : 1 ≤ T := by
    have : 0 < T := Nat.ceil_pos.mpr (mul_pos hc1_pos hpRoot_pos)
    omega
  have hT_ge : c₁ * pRoot ≤ (T : ℝ) := Nat.le_ceil _
  have hT_pred_lt : ((T - 1 : ℕ) : ℝ) < c₁ * pRoot := by
    have h1 : (T : ℝ) < c₁ * pRoot + 1 := Nat.ceil_lt_add_one (le_of_lt (mul_pos hc1_pos hpRoot_pos))
    have h2 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub hT_pos, Nat.cast_one]
    linarith
  by_cases hT1 : T = 1
  · -- Case T = 1: p^(1/D) ≤ C₀, so the trivial scalar lift (x.val • one) satisfies the bound.
    have hpRoot_le_C0 : pRoot ≤ C₀ := by
      have h1 : (1 / C₀) * pRoot ≤ 1 := by simpa [hT1, c₁] using hT_ge
      rw [one_div, inv_mul_le_iff₀ hC0_pos] at h1
      linarith
    have hp_le : (p : ℝ) ≤ C₀ ^ (D - 1) * pRoot := by
      have hsplit : pRoot ^ D = pRoot ^ (D - 1) * pRoot := by
        conv_lhs => rw [← Nat.sub_add_cancel hD_ge1, pow_succ]
      rw [← hpRoot_pow, hsplit]
      have hpow_le : pRoot ^ (D - 1) ≤ C₀ ^ (D - 1) :=
        pow_le_pow_left₀ (le_of_lt hpRoot_pos) hpRoot_le_C0 (D - 1)
      exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt hpRoot_pos)
    let u : (Fin b → Bool) → ℤ := fun K => (ZMod.val x : ℤ) * mqOne b K
    refine ⟨u, ?_, ?_⟩
    · rw [hred.2.2.1, hred.1, mul_one]
      simp
    · have hsum_sq :
          Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => ((u I : ℤ) : ℝ) ^ 2) =
            ((ZMod.val x : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single (mqEmpty b)]
        · simp [u, hring.1.1]
        · intro I _ hIne; simp [u, hring.1.2 I hIne]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      rw [hsum_sq, Real.sqrt_sq (Nat.cast_nonneg _)]
      have hx_le_p : ((ZMod.val x : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_of_lt (ZMod.val_lt x)
      have hsqrtD_ge1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hD_ge1)
      have h3_ge1 : (1 : ℝ) ≤ (3 : ℝ) * Real.sqrt (D : ℝ) := by linarith
      have hC0pow_nonneg : (0 : ℝ) ≤ C₀ ^ (D - 1) * pRoot := by positivity
      calc ((ZMod.val x : ℕ) : ℝ) ≤ (p : ℝ) := hx_le_p
        _ ≤ C₀ ^ (D - 1) * pRoot := hp_le
        _ ≤ ((3 : ℝ) * Real.sqrt (D : ℝ)) * (C₀ ^ (D - 1) * pRoot) :=
            le_mul_of_one_le_left hC0pow_nonneg h3_ge1
        _ = ((3 : ℝ) * Real.sqrt (D : ℝ) * C₀ ^ (D - 1)) * pRoot := by ring
  · -- Case T ≥ 2: iterated Cauchy-Davenport covering on box images.
    have hT_ge2 : 2 ≤ T := by omega
    let box : ℕ → Finset ((Fin b → Bool) → ℤ) := fun M =>
      Fintype.piFinset (fun (_ : Fin b → Bool) => (Finset.range M).image (fun (k : ℕ) => (k : ℤ)))
    have hmem_box : ∀ (M : ℕ) (u : (Fin b → Bool) → ℤ),
        u ∈ box M ↔ ∀ (I : Fin b → Bool), (0 : ℤ) ≤ u I ∧ u I < (M : ℤ) := by
      intro M u
      simp only [box, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h I
        rcases h I with ⟨k, hk, hku⟩
        rw [← hku]; omega
      · intro h I
        refine ⟨(u I).toNat, ?_, ?_⟩
        · have hI := h I; omega
        · have hI := h I; omega
    have hbox_card : ∀ (M : ℕ), (box M).card = M ^ D := by
      intro M
      simp only [box, Fintype.card_piFinset]
      have h1 : ((Finset.range M).image (fun (k : ℕ) => (k : ℤ))).card = M := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      simp [h1, D]
    let A : Finset (ZMod p) := (box T).image (mqReduce b p r)
    have hA_card : A.card = T ^ D := by
      have hinj : Set.InjOn (mqReduce b p r) (box T : Set ((Fin b → Bool) → ℤ)) := by
        intro u hu v hv huv
        exact mqReduce_box_injective b n hn_pos hn_indep p hp r hr T hT_pos hT_pred_lt u v
          ((hmem_box T u).mp hu) ((hmem_box T v).mp hv) huv
      rw [Finset.card_image_of_injOn hinj, hbox_card T]
    have hA_ge2 : 2 ≤ A.card := by
      rw [hA_card]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 0 < 2) hD_ge1
        _ ≤ T ^ D := Nat.pow_le_pow_left hT_ge2 D
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    let S : ℕ → Finset (ZMod p) := fun k => (box (k * (T - 1) + 1)).image (mqReduce b p r)
    have hS_ne : ∀ (k : ℕ), (S k).Nonempty := by
      intro k
      refine ⟨mqReduce b p r (fun _ => 0), Finset.mem_image.mpr ⟨fun _ => 0, ?_, rfl⟩⟩
      rw [hmem_box]
      intro _; omega
    have hS_step : ∀ (k : ℕ),
        Finset.image (fun (xy : Prod (ZMod p) (ZMod p)) => Prod.fst xy + Prod.snd xy)
          (Finset.product (S k) A) ⊆ S (k + 1) := by
      intro k z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x₁, x₂⟩, hxy, rfl⟩
      rcases Finset.mem_product.mp hxy with ⟨hx₁, hx₂⟩
      rcases Finset.mem_image.mp hx₁ with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨v, hv, rfl⟩
      refine Finset.mem_image.mpr ⟨fun I => u I + v I, ?_, hred.2.1 u v⟩
      rw [hmem_box] at hu hv ⊢
      intro I
      have huI := hu I
      have hvI := hv I
      have hmul_eq : (((k + 1) * (T - 1) + 1 : ℕ) : ℤ) =
          ((k * (T - 1) + 1 : ℕ) : ℤ) + ((T : ℤ) - 1) := by
        have hT1' : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by
          rw [Nat.cast_sub hT_pos, Nat.cast_one]
        push_cast
        rw [hT1']
        ring
      omega
    have hS_card : ∀ (k : ℕ), 1 ≤ k → min p (k * (A.card - 1) + 1) ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
        cases k with
        | zero =>
          have hS1 : S 1 = A := by
            simp only [S, A]
            congr 2
            omega
          rw [hS1]
          have h1 : 1 * (A.card - 1) + 1 = A.card := by omega
          rw [h1]
          exact min_le_right p A.card
        | succ k =>
          have hprev := ihk (by omega)
          have hcd := cauchyDavenport_zmod p hp (S (k + 1)) A (hS_ne (k + 1)) hA_ne
          have hle := le_trans hcd (Finset.card_le_card (hS_step (k + 1)))
          have hmin_step :
              min p ((k + 1 + 1) * (A.card - 1) + 1) ≤ min p ((S (k + 1)).card + A.card - 1) := by
            by_cases hfull : p ≤ (k + 1) * (A.card - 1) + 1
            · have hSp : p ≤ (S (k + 1)).card := by
                have := le_trans (le_min (le_refl p) hfull) hprev
                exact this
              have h1 : p ≤ (S (k + 1)).card + A.card - 1 := by omega
              calc min p ((k + 1 + 1) * (A.card - 1) + 1) ≤ p := min_le_left _ _
                _ = min p ((S (k + 1)).card + A.card - 1) := (min_eq_left h1).symm
            · have hle1 : (k + 1) * (A.card - 1) + 1 ≤ (S (k + 1)).card := by
                have hmin_eq : min p ((k + 1) * (A.card - 1) + 1) = (k + 1) * (A.card - 1) + 1 :=
                  min_eq_right (by omega)
                rwa [hmin_eq] at hprev
              have h2 : (k + 1 + 1) * (A.card - 1) + 1 ≤ (S (k + 1)).card + A.card - 1 := by
                have : (k + 1 + 1) * (A.card - 1) = (k + 1) * (A.card - 1) + (A.card - 1) := by ring
                omega
              exact min_le_min_left p h2
          exact le_trans hmin_step hle
    -- Choose m = ⌈2 * C₀^D⌉ so that m * (|A| - 1) ≥ p, forcing S m = univ.
    set m : ℕ := Nat.ceil ((2 : ℝ) * C₀ ^ D)
    have hC0D_ge1 : (1 : ℝ) ≤ C₀ ^ D := one_le_pow₀ hC0_ge1
    have hm_ge1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := le_trans (by linarith : (1 : ℝ) ≤ 2 * C₀ ^ D) (Nat.le_ceil _)
      exact_mod_cast this
    have hm_le_3C0D : (m : ℝ) ≤ (3 : ℝ) * C₀ ^ D := by
      have hlt : (m : ℝ) < (2 : ℝ) * C₀ ^ D + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hA_real : (p : ℝ) / C₀ ^ D ≤ (A.card : ℝ) := by
      rw [hA_card]
      have hpow : (c₁ * pRoot) ^ D ≤ (T : ℝ) ^ D :=
        pow_le_pow_left₀ (le_of_lt (mul_pos hc1_pos hpRoot_pos)) hT_ge D
      rw [mul_pow, hpRoot_pow] at hpow
      have hc1_pow : c₁ ^ D = 1 / C₀ ^ D := by
        simp [c₁, one_div, inv_pow]
      rw [hc1_pow] at hpow
      have hcast : ((T ^ D : ℕ) : ℝ) = (T : ℝ) ^ D := by push_cast; rfl
      rw [hcast]
      linarith [show 1 / C₀ ^ D * (p : ℝ) = (p : ℝ) / C₀ ^ D by ring]
    have hmA_ge_p : p ≤ m * (A.card - 1) := by
      have h1 : (A.card : ℝ) ≤ (2 : ℝ) * ((A.card - 1 : ℕ) : ℝ) := by
        have hnat : A.card ≤ 2 * (A.card - 1) := by omega
        exact_mod_cast hnat
      have h2 : (2 : ℝ) * C₀ ^ D ≤ (m : ℝ) := Nat.le_ceil _
      have hC0D_pos : (0 : ℝ) < C₀ ^ D := by positivity
      have h3 : (p : ℝ) ≤ (m : ℝ) * ((A.card - 1 : ℕ) : ℝ) := by
        have hdiv : (p : ℝ) / ((2 : ℝ) * C₀ ^ D) ≤ ((A.card - 1 : ℕ) : ℝ) := by
          have := div_le_div_of_nonneg_right hA_real (by norm_num : (0 : ℝ) ≤ 2)
          rw [div_div, mul_comm (C₀ ^ D) 2] at this
          linarith
        have hmul := mul_le_mul h2 hdiv (by positivity) (by positivity)
        have hcancel : (2 : ℝ) * C₀ ^ D * ((p : ℝ) / ((2 : ℝ) * C₀ ^ D)) = (p : ℝ) :=
          mul_div_cancel₀ (p : ℝ) (by positivity)
        linarith
      exact_mod_cast h3
    have hSm_univ : S m = Finset.univ := by
      apply Finset.eq_univ_of_card
      have h1 := hS_card m hm_ge1
      have hmin : min p (m * (A.card - 1) + 1) = p := min_eq_left (by omega)
      rw [hmin] at h1
      have hle : (S m).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      rw [ZMod.card p] at hle ⊢
      exact le_antisymm hle h1
    have hx_mem : x ∈ S m := by rw [hSm_univ]; exact Finset.mem_univ x
    rcases Finset.mem_image.mp hx_mem with ⟨u, hu, hφu⟩
    refine ⟨u, hφu, ?_⟩
    have hu_bounds := (hmem_box (m * (T - 1) + 1) u).mp hu
    have hcoord_sq : ∀ (I : Fin b → Bool),
        ((u I : ℤ) : ℝ) ^ 2 ≤ ((m : ℝ) * ((T - 1 : ℕ) : ℝ)) ^ 2 := by
      intro I
      have hI := hu_bounds I
      have h0 : (0 : ℝ) ≤ ((u I : ℤ) : ℝ) := by exact_mod_cast hI.1
      have hle : ((u I : ℤ) : ℝ) ≤ (m : ℝ) * ((T - 1 : ℕ) : ℝ) := by
        have hnat : u I ≤ ((m * (T - 1) : ℕ) : ℤ) := by omega
        have hr : ((u I : ℤ) : ℝ) ≤ ((m * (T - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul] using hr
      exact pow_le_pow_left₀ h0 hle 2
    have hsum_le :
        Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => ((u I : ℤ) : ℝ) ^ 2) ≤
          (D : ℝ) * ((m : ℝ) * ((T - 1 : ℕ) : ℝ)) ^ 2 := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b → Bool)))
        (fun I _ => hcoord_sq I)
      rw [Finset.sum_const, Finset.card_univ] at hle
      have hcard : Fintype.card (Fin b → Bool) = D := by simp [D]
      rw [hcard, nsmul_eq_mul] at hle
      exact hle
    have hsqrt_le :
        Real.sqrt (Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => ((u I : ℤ) : ℝ) ^ 2)) ≤
          Real.sqrt (D : ℝ) * ((m : ℝ) * ((T - 1 : ℕ) : ℝ)) := by
      calc Real.sqrt (Finset.sum (Finset.univ : Finset (Fin b → Bool))
              (fun I => ((u I : ℤ) : ℝ) ^ 2))
          ≤ Real.sqrt ((D : ℝ) * ((m : ℝ) * ((T - 1 : ℕ) : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt (D : ℝ) * Real.sqrt (((m : ℝ) * ((T - 1 : ℕ) : ℝ)) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg D) _
        _ = Real.sqrt (D : ℝ) * ((m : ℝ) * ((T - 1 : ℕ) : ℝ)) := by
            rw [Real.sqrt_sq (by positivity)]
    have hprod_bound :
        (m : ℝ) * ((T - 1 : ℕ) : ℝ) ≤ (3 : ℝ) * C₀ ^ (D - 1) * pRoot := by
      have h1 : (m : ℝ) * ((T - 1 : ℕ) : ℝ) ≤ ((3 : ℝ) * C₀ ^ D) * (c₁ * pRoot) :=
        mul_le_mul hm_le_3C0D (le_of_lt hT_pred_lt) (Nat.cast_nonneg _) (by positivity)
      have hC0_cancel : C₀ ^ D * c₁ = C₀ ^ (D - 1) := by
        have hsplit : C₀ ^ D = C₀ ^ (D - 1) * C₀ := by
          conv_lhs => rw [← Nat.sub_add_cancel hD_ge1, pow_succ]
        rw [hsplit, mul_assoc]
        have : C₀ * c₁ = 1 := mul_one_div_cancel (ne_of_gt hC0_pos)
        rw [this, mul_one]
      calc (m : ℝ) * ((T - 1 : ℕ) : ℝ)
          ≤ ((3 : ℝ) * C₀ ^ D) * (c₁ * pRoot) := h1
        _ = (3 : ℝ) * (C₀ ^ D * c₁) * pRoot := by ring
        _ = (3 : ℝ) * C₀ ^ (D - 1) * pRoot := by rw [hC0_cancel]
    calc Real.sqrt (Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => ((u I : ℤ) : ℝ) ^ 2))
        ≤ Real.sqrt (D : ℝ) * ((m : ℝ) * ((T - 1 : ℕ) : ℝ)) := hsqrt_le
      _ ≤ Real.sqrt (D : ℝ) * ((3 : ℝ) * C₀ ^ (D - 1) * pRoot) :=
          mul_le_mul_of_nonneg_left hprod_bound (Real.sqrt_nonneg _)
      _ = ((3 : ℝ) * Real.sqrt (D : ℝ) * C₀ ^ (D - 1)) * pRoot := by ring

/-- Constructs a tie-broken minimal-Euclidean-norm lift L : ZMod p → R of norm O(p^(1 / 2^b)) and
proves the exact midpoint theorem 2 L((a + y) / 2) = L(a) + L(y) whenever L(a) and L(y) agree modulo
2 coordinatewise. -/
theorem mqMinimalLift_exists_and_midpoint :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (p : ℕ), Nat.Prime p → p ≠ (2 : ℕ) → ∀ (r : Fin b →
      ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) → ∃ (L : ZMod p → (Fin b → Bool) →
      ℤ), (∀ (x : ZMod p), mqReduce b p r (L x) = x) ∧ (∀ (x : ZMod p),
      Real.sqrt (Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun (I : Fin b →
      Bool) => ((L x I : ℤ) : ℝ) ^ (2 : ℕ))) ≤ ((3 : ℝ) * Real.sqrt (((2 : ℕ) ^ b : ℕ) : ℝ) *
      (mqRealConst b n) ^ ((2 : ℕ) ^ b - (1 : ℕ))) * Real.rpow (p : ℝ) ((1 : ℝ) /
      (((2 : ℕ) ^ b : ℕ) : ℝ))) ∧ (∀ (x : ZMod p), ∀ (u : (Fin b → Bool) → ℤ), mqReduce b p r u = x →
      mqSqNorm b (L x) ≤ mqSqNorm b u) ∧ (∀ (a : ZMod p), ∀ (y : ZMod p), (∀ (I : Fin b → Bool),
      ∃ (q : ℤ), L a I - L y I = (2 : ℤ) * q) → ∀ (I : Fin b →
      Bool), (2 : ℤ) * L ((a + y) * ZMod.inv p (2 : ZMod p)) I = L a I + L y I) := by
  intro b n hn_pos hn_indep p hp hp2 r hr
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hlex := mqLexLt_props b
  have hred := mqReduce_hom_and_norm_dvd b n p hp r hr
  -- Define the combined strict total order: squared norm first, then lex tie-breaking.
  let ltComb : ((Fin b → Bool) → ℤ) → ((Fin b → Bool) → ℤ) → Prop := fun u v =>
    mqSqNorm b u < mqSqNorm b v ∨ (mqSqNorm b u = mqSqNorm b v ∧ mqLexLt b u v)
  have hlt_irrefl : ∀ (u : (Fin b → Bool) → ℤ), ¬ ltComb u u := by
    intro u h
    rcases h with h1 | ⟨_, h2⟩
    · exact lt_irrefl _ h1
    · exact hlex.1 u h2
  have hlt_trans : ∀ (u v w : (Fin b → Bool) → ℤ), ltComb u v → ltComb v w → ltComb u w := by
    intro u v w h1 h2
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, hlex.2.1 u v w l1 l2⟩
  have hlt_trich : ∀ (u v : (Fin b → Bool) → ℤ), u ≠ v → ltComb u v ∨ ltComb v u := by
    intro u v huv
    rcases lt_trichotomy (mqSqNorm b u) (mqSqNorm b v) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases hlex.2.2.1 u v huv with l | l
      · exact Or.inl (Or.inr ⟨h, l⟩)
      · exact Or.inr (Or.inr ⟨h.symm, l⟩)
    · exact Or.inr (Or.inl h)
  -- Every nonempty finite set has a ltComb-minimum.
  have hex_min_finset : ∀ (S : Finset ((Fin b → Bool) → ℤ)), S.Nonempty →
      ∃ (m : (Fin b → Bool) → ℤ), m ∈ S ∧ ∀ (u : (Fin b → Bool) → ℤ), u ∈ S → ¬ ltComb u m := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hS)
    | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · rcases ih hs with ⟨m, hm, hmin⟩
        by_cases ham : a = m
        · subst ham
          refine ⟨a, Finset.mem_insert_self a s, fun u hu => ?_⟩
          rcases Finset.mem_insert.mp hu with hEq | hus
          · rw [hEq]; exact hlt_irrefl a
          · exact hmin u hus
        · rcases hlt_trich a m ham with hlt | hgt
          · refine ⟨a, Finset.mem_insert_self a s, fun u hu => ?_⟩
            rcases Finset.mem_insert.mp hu with hEq | hus
            · rw [hEq]; exact hlt_irrefl a
            · intro hua
              exact hmin u hus (hlt_trans u a m hua hlt)
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu => ?_⟩
            rcases Finset.mem_insert.mp hu with hEq | hus
            · rw [hEq]; intro hma; exact hlt_irrefl a (hlt_trans a m a hma hgt)
            · exact hmin u hus
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_singleton_self a, fun u hu => ?_⟩
        rw [Finset.mem_singleton.mp hu]
        exact hlt_irrefl a
  -- For each x : ZMod p, construct a global ltComb-minimal lift L x inside the covering ball.
  have hex_lift : ∀ (x : ZMod p),
      ∃ (v : (Fin b → Bool) → ℤ),
        mqReduce b p r v = x ∧
        Real.sqrt (Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun (I : Fin b → Bool) => ((v I : ℤ) : ℝ) ^ (2 : ℕ))) ≤
          ((3 : ℝ) * Real.sqrt (((2 : ℕ) ^ b : ℕ) : ℝ) *
            (mqRealConst b n) ^ ((2 : ℕ) ^ b - (1 : ℕ))) *
            Real.rpow (p : ℝ) ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) ∧
        (∀ (u : (Fin b → Bool) → ℤ), mqReduce b p r u = x → ¬ ltComb u v) := by
    intro x
    rcases mqReduce_covering_lift_exists b n hn_pos hn_indep p hp r hr x with ⟨u₀, hu₀_red, hu₀_norm⟩
    set B : ℤ := mqSqNorm b u₀
    let ball : Finset ((Fin b → Bool) → ℤ) :=
      Fintype.piFinset (fun (_ : Fin b → Bool) => Finset.Icc (-B) B)
    let Fx : Finset ((Fin b → Bool) → ℤ) :=
      ball.filter (fun u => mqReduce b p r u = x ∧ mqSqNorm b u ≤ B)
    have hmem_ball : ∀ (u : (Fin b → Bool) → ℤ), mqSqNorm b u ≤ B → u ∈ ball := by
      intro u huB
      simp only [ball, Fintype.mem_piFinset, Finset.mem_Icc]
      intro I
      have hsq_le : (u I) ^ 2 ≤ mqSqNorm b u := by
        unfold mqSqNorm
        exact Finset.single_le_sum (fun J _ => sq_nonneg (u J)) (Finset.mem_univ I)
      have h1 : (u I) ^ 2 ≤ B := le_trans hsq_le huB
      have h2 : -((u I) ^ 2) ≤ u I ∧ u I ≤ (u I) ^ 2 := by
        constructor <;> nlinarith
      constructor <;> linarith
    have hu₀_mem : u₀ ∈ Fx :=
      Finset.mem_filter.mpr ⟨hmem_ball u₀ (le_refl B), hu₀_red, le_refl B⟩
    rcases hex_min_finset Fx ⟨u₀, hu₀_mem⟩ with ⟨v, hvFx, hvmin⟩
    rcases Finset.mem_filter.mp hvFx with ⟨_, hv_red, hvB⟩
    refine ⟨v, hv_red, ?_, ?_⟩
    · have hreal_le :
          Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => ((v I : ℤ) : ℝ) ^ 2) ≤
            Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => ((u₀ I : ℤ) : ℝ) ^ 2) := by
        have hvB' : ((mqSqNorm b v : ℤ) : ℝ) ≤ ((mqSqNorm b u₀ : ℤ) : ℝ) := by exact_mod_cast hvB
        simpa [mqSqNorm] using hvB'
      exact le_trans (Real.sqrt_le_sqrt hreal_le) hu₀_norm
    · intro u hu_red hlt
      have huB : mqSqNorm b u ≤ B := by
        rcases hlt with h1 | ⟨h1, _⟩ <;> omega
      have huFx : u ∈ Fx := Finset.mem_filter.mpr ⟨hmem_ball u huB, hu_red, huB⟩
      exact hvmin u huFx hlt
  choose L hL_red hL_bound hL_min using hex_lift
  have hL_sqmin : ∀ (x : ZMod p), ∀ (u : (Fin b → Bool) → ℤ),
      mqReduce b p r u = x → mqSqNorm b (L x) ≤ mqSqNorm b u := by
    intro x u hu
    by_contra hlt
    push Not at hlt
    exact hL_min x u hu (Or.inl hlt)
  -- Exact Midpoint Theorem via the parallelogram identity and translation-invariant lex tie-breaking.
  have hmid : ∀ (a y : ZMod p),
      (∀ (I : Fin b → Bool), ∃ (q : ℤ), L a I - L y I = (2 : ℤ) * q) →
      ∀ (I : Fin b → Bool),
        (2 : ℤ) * L ((a + y) * ZMod.inv p (2 : ZMod p)) I = L a I + L y I := by
    intro a y heven
    let m : (Fin b → Bool) → ℤ := fun I => (L a I + L y I) / 2
    let d : (Fin b → Bool) → ℤ := fun I => (L a I - L y I) / 2
    have hmd : ∀ (I : Fin b → Bool), 2 * m I = L a I + L y I ∧ 2 * d I = L a I - L y I := by
      intro I
      rcases heven I with ⟨q, hq⟩
      have h1 : L a I + L y I = 2 * (L y I + q) := by linarith
      have h2 : L a I - L y I = 2 * q := hq
      constructor <;> simp only [m, d] <;> omega
    have hLa_eq : L a = fun I => m I + d I := by
      funext I; have := hmd I; omega
    have hLy_eq : L y = fun I => m I - d I := by
      funext I; have := hmd I; omega
    set c : ZMod p := (a + y) * ZMod.inv p (2 : ZMod p)
    have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime p hp hp2
    have h2c : (2 : ZMod p) * c = a + y := by
      have hinv : ZMod.inv p (2 : ZMod p) = (2 : ZMod p)⁻¹ := rfl
      simp only [c, hinv]
      rw [mul_comm (a + y), ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    have hφm : mqReduce b p r m = c := by
      have h2m_red : (2 : ZMod p) * mqReduce b p r m = a + y := by
        have h1 : (fun I => (2 : ℤ) * m I) = fun I => L a I + L y I := by
          funext I; exact (hmd I).1
        have h2 := congrArg (mqReduce b p r) h1
        rw [hred.2.2.1, hred.2.1, hL_red a, hL_red y] at h2
        simpa using h2
      have hmul_eq : (2 : ZMod p) * mqReduce b p r m = (2 : ZMod p) * c := h2m_red.trans h2c.symm
      exact mul_left_cancel₀ h2ne hmul_eq
    set w : (Fin b → Bool) → ℤ := L c
    let u : (Fin b → Bool) → ℤ := fun I => w I + d I
    let v : (Fin b → Bool) → ℤ := fun I => w I - d I
    have hφu : mqReduce b p r u = a := by
      have h1 : mqReduce b p r (L a) = mqReduce b p r m + mqReduce b p r d := by
        rw [hLa_eq, hred.2.1]
      rw [hred.2.1, hL_red c, ← hφm, ← h1, hL_red a]
    have hφv : mqReduce b p r v = y := by
      have hsub : ∀ (f g : (Fin b → Bool) → ℤ),
          mqReduce b p r (fun I => f I - g I) = mqReduce b p r f - mqReduce b p r g := by
        intro f g
        have h1 : (fun I => f I - g I) = fun I => f I + (-1 : ℤ) * g I := by funext I; ring
        rw [h1, hred.2.1, hred.2.2.1]; ring
      have h1 : mqReduce b p r (L y) = mqReduce b p r m - mqReduce b p r d := by
        rw [hLy_eq, hsub]
      rw [hsub, hL_red c, ← hφm, ← h1, hL_red y]
    -- Parallelogram identity for (m, d) and (w, d).
    have hpara : ∀ (f g : (Fin b → Bool) → ℤ),
        mqSqNorm b (fun I => f I + g I) + mqSqNorm b (fun I => f I - g I) =
          2 * mqSqNorm b f + 2 * mqSqNorm b g := by
      intro f g
      unfold mqSqNorm
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      ring
    have hwm_le : mqSqNorm b w ≤ mqSqNorm b m := hL_sqmin c m hφm
    have hLa_le : mqSqNorm b (L a) ≤ mqSqNorm b u := hL_sqmin a u hφu
    have hLy_le : mqSqNorm b (L y) ≤ mqSqNorm b v := hL_sqmin y v hφv
    have hpm := hpara m d
    have hpw := hpara w d
    rw [← hLa_eq, ← hLy_eq] at hpm
    have hwm_eq : mqSqNorm b w = mqSqNorm b m := by linarith
    have hLa_eq_sq : mqSqNorm b (L a) = mqSqNorm b u := by linarith
    -- Lex tie-breaking forces w = m.
    have hwm : w = m := by
      by_contra hne
      rcases hlex.2.2.1 w m hne with hlt_wm | hlt_mw
      · -- If w <lex m, then u = w + d <lex m + d = L a with equal squared norm, contradicting minimality of L a.
        have hlt_uLa : mqLexLt b u (L a) := by
          rw [hLa_eq]
          exact (hlex.2.2.2 w m d).mp hlt_wm
        exact hL_min a u hφu (Or.inr ⟨hLa_eq_sq.symm, hlt_uLa⟩)
      · -- If m <lex w, equal squared norm contradicts minimality of L c = w.
        exact hL_min c m hφm (Or.inr ⟨hwm_eq.symm, hlt_mw⟩)
    intro I
    have h1 := congrFun hwm I
    change 2 * w I = L a I + L y I
    rw [h1]
    exact (hmd I).1
  exact ⟨L, hL_red, hL_bound, hL_sqmin, hmid⟩

end Erdos66
