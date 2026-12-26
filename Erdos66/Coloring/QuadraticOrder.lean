module

public import Erdos66.Coloring.Basic

/-! # A multiquadratic order, its real embeddings and its norm -/

@[expose] public section

namespace Erdos66

/-- The empty-subset indicator on Fin b, mapping every index to false. -/
noncomputable def mqEmpty : ∀ (b : ℕ), Fin b → Bool := fun _ _ => Bool.false

/-- The multiplicative identity element of the concrete rank-2^b multiquadratic order, taking value
1 at the empty mask and 0 elsewhere. -/
noncomputable def mqOne : ∀ (b : ℕ), (Fin b → Bool) → ℤ :=
  fun (b : ℕ) (K : Fin b → Bool) =>
      Finset.prod (Finset.univ : Finset (Fin b)) (fun (i : Fin b) => cond (K i) (0 : ℤ) (1 : ℤ))

/-- The subproduct of a tuple n : Fin b → ℕ over the coordinates where a Boolean mask I takes the
value true. -/
noncomputable def mqSubprod : ∀ (b : ℕ), (Fin b → ℕ) → (Fin b → Bool) → ℕ :=
  fun (b : ℕ) (n : Fin b → ℕ) (I : Fin b → Bool) =>
      Finset.prod (Finset.univ : Finset (Fin b)) (fun (i : Fin b) => cond (I i) (n i) (1 : ℕ))

/-- The integer intersection cocycle weight multiplying n i over all coordinates i where both
Boolean masks I and J are true. -/
noncomputable def mqWeight : ∀ (b : ℕ), (Fin b → ℕ) → (Fin b → Bool) → (Fin b → Bool) → ℤ :=
  fun (b : ℕ) (n : Fin b → ℕ) (I : Fin b → Bool) (J : Fin b → Bool) =>
      Finset.prod (Finset.univ : Finset (Fin b))
        (fun (i : Fin b) => cond (Bool.and (I i) (J i)) (n i : ℤ) (1 : ℤ))

/-- The coordinatewise exclusive-or of two Boolean subsets of Fin b, corresponding to symmetric
difference. -/
noncomputable def mqXor : ∀ (b : ℕ), (Fin b → Bool) → (Fin b → Bool) → Fin b → Bool :=
  fun (b : ℕ) (I : Fin b → Bool) (J : Fin b → Bool) (i : Fin b) => Bool.xor (I i) (J i)

/-- Decodes a natural number m into a Boolean mask on Fin b by reading bit i via Nat.testBit m i. -/
noncomputable def mqFromIdx : ∀ (b : ℕ), ℕ → Fin b → Bool :=
  fun (b : ℕ) (m : ℕ) (i : Fin b) => Nat.testBit m (Fin.val i)

/-- Encodes a Boolean mask I : Fin b → Bool as its binary natural number ∑_{i < b} cond (I i) (2^i)
0 in {0, ..., 2^b - 1}. -/
noncomputable def mqToIdx : ∀ (b : ℕ), (Fin b → Bool) → ℕ :=
  fun (b : ℕ) (I : Fin b → Bool) =>
      Finset.sum (Finset.univ : Finset (Fin b))
        (fun (i : Fin b) => cond (I i) ((2 : ℕ) ^ (Fin.val i)) (0 : ℕ))

/-- The Walsh sign character χ(σ, I) in {-1, 1} multiplying boolSign(σ i) over all coordinates i
where I i is true. -/
noncomputable def mqSign : ∀ (b : ℕ), (Fin b → Bool) → (Fin b → Bool) → ℤ :=
  fun (b : ℕ) (σ : Fin b → Bool) (I : Fin b → Bool) =>
      Finset.prod (Finset.univ : Finset (Fin b))
        (fun (i : Fin b) => cond (I i) (boolSign (σ i)) (1 : ℤ))

/-- The sum ∑_I √(mqSubprod b n I) bounding the real embeddings of elements of the multiquadratic
order in terms of their sup-norm. -/
noncomputable def mqRealConst : ∀ (b : ℕ), (Fin b → ℕ) → ℝ :=
  fun (b : ℕ) (n : Fin b → ℕ) =>
      Finset.sum (Finset.univ : Finset (Fin b → Bool))
        (fun (I : Fin b → Bool) => Real.sqrt ((mqSubprod b n I : ℕ) : ℝ))

/-- The canonical real embedding of the multiquadratic order sending α to ∑_I α(I) * √(mqSubprod b n
I). -/
noncomputable def mqRealEmbed : ∀ (b : ℕ), (Fin b → ℕ) → ((Fin b → Bool) → ℤ) → ℝ :=
  fun (b : ℕ) (n : Fin b → ℕ) (α : (Fin b → Bool) → ℤ) =>
      Finset.sum (Finset.univ : Finset (Fin b → Bool))
        (fun (I : Fin b → Bool) => ((α I : ℤ) : ℝ) * Real.sqrt ((mqSubprod b n I : ℕ) : ℝ))

/-- The multiquadratic order multiplication on (Fin b → Bool) → ℤ with basis law e_I * e_J =
mqWeight(I, J) * e_{I ⊕ J}. -/
noncomputable def mqMul :
    ∀ (b : ℕ), (Fin b → ℕ) → ((Fin b → Bool) → ℤ) → ((Fin b → Bool) → ℤ) → (Fin b → Bool) → ℤ :=
  fun (b : ℕ) (n : Fin b → ℕ) (α : (Fin b → Bool) → ℤ) (β : (Fin b → Bool) → ℤ)
        (K : Fin b → Bool) =>
      Finset.sum (Finset.univ : Finset (Fin b → Bool))
        (fun (I : Fin b → Bool) => α I * β (mqXor b I K) * mqWeight b n I (mqXor b I K))

/-- Establishes that mqToIdx and mqFromIdx form mutually inverse bijections between Fin b → Bool and
{0, ..., 2^b - 1}. -/
theorem mqIdx_bijection :
    ∀ (b : ℕ), (∀ (I : Fin b → Bool), mqToIdx b I < (2 : ℕ) ^ b) ∧ (∀ (I : Fin b →
      Bool), mqFromIdx b (mqToIdx b I) = I) ∧ (∀ (m : ℕ), m < (2 : ℕ) ^ b →
      mqToIdx b (mqFromIdx b m) = m) := by
  intro b
  induction b with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro I
      simp [mqToIdx]
    · intro I
      funext i
      exact Fin.elim0 i
    · intro m hm
      simp [mqToIdx]
      omega
  | succ b ih =>
    rcases ih with ⟨ih_lt, ih_left, ih_right⟩
    have hsplit : ∀ (I : Fin (b + 1) → Bool),
        mqToIdx (b + 1) I =
          mqToIdx b (fun (j : Fin b) => I (Fin.castSucc j)) +
            cond (I (Fin.last b)) ((2 : ℕ) ^ b) (0 : ℕ) := by
      intro I
      unfold mqToIdx
      rw [Fin.sum_univ_castSucc]
      rfl
    have hlt : ∀ (I : Fin (b + 1) → Bool), mqToIdx (b + 1) I < (2 : ℕ) ^ (b + 1) := by
      intro I
      rw [hsplit I, pow_succ]
      have h1 := ih_lt (fun (j : Fin b) => I (Fin.castSucc j))
      cases hlast : I (Fin.last b) <;> simp <;> omega
    have hleft : ∀ (I : Fin (b + 1) → Bool), mqFromIdx (b + 1) (mqToIdx (b + 1) I) = I := by
      intro I
      funext i
      unfold mqFromIdx
      rw [hsplit I]
      set x := mqToIdx b (fun (j : Fin b) => I (Fin.castSucc j))
      have hxlt : x < 2 ^ b := ih_lt (fun (j : Fin b) => I (Fin.castSucc j))
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.val_last]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hlast : I (Fin.last b)
        · simp only [Bool.cond_false, add_zero]
          have hdiv : x / 2 ^ b = 0 := Nat.div_eq_of_lt hxlt
          simp [hdiv]
        · simp only [Bool.cond_true]
          have hdiv : (x + 2 ^ b) / 2 ^ b = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hxlt]
          simp [hdiv]
      · intro j
        simp only [Fin.val_castSucc]
        have hprev : Nat.testBit x (Fin.val j) = I (Fin.castSucc j) := by
          have := congrFun (ih_left (fun (t : Fin b) => I (Fin.castSucc t))) j
          simpa [mqFromIdx, x] using this
        rw [← hprev]
        cases hlast : I (Fin.last b)
        · simp
        · simp only [Bool.cond_true]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hjlt : j.val < b := j.isLt
          have hpow : 2 ^ b = 2 * 2 ^ (b - j.val - 1) * 2 ^ j.val := by
            calc 2 ^ b = 2 ^ ((b - j.val - 1 + 1) + j.val) := by congr 1; omega
              _ = 2 ^ (b - j.val - 1 + 1) * 2 ^ j.val := pow_add _ _ _
              _ = 2 * 2 ^ (b - j.val - 1) * 2 ^ j.val := by rw [pow_succ]; ring
          have hdiv : (x + 2 ^ b) / 2 ^ j.val = x / 2 ^ j.val + 2 * 2 ^ (b - j.val - 1) := by
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val)]
          simp [hdiv, Nat.add_mul_mod_self_left]
    have hright : ∀ (m : ℕ), m < (2 : ℕ) ^ (b + 1) → mqToIdx (b + 1) (mqFromIdx (b + 1) m) = m := by
      intro m hm
      rw [hsplit]
      set q := m / 2 ^ b
      set r := m % 2 ^ b
      have hqr : r + 2 ^ b * q = m := Nat.mod_add_div m (2 ^ b)
      have hrlt : r < 2 ^ b := Nat.mod_lt m (Nat.two_pow_pos b)
      have hqlt : q < 2 := by
        rw [pow_succ] at hm
        have := Nat.div_lt_of_lt_mul (by linarith : m < 2 ^ b * 2)
        exact this
      have hlow : (fun (j : Fin b) => mqFromIdx (b + 1) m (Fin.castSucc j)) = mqFromIdx b r := by
        funext j
        unfold mqFromIdx
        simp only [Fin.val_castSucc]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hjlt : j.val < b := j.isLt
        have hpow : 2 ^ b * q = (2 * 2 ^ (b - j.val - 1) * q) * 2 ^ j.val := by
          have h2 : 2 ^ b = 2 * 2 ^ (b - j.val - 1) * 2 ^ j.val := by
            calc 2 ^ b = 2 ^ ((b - j.val - 1 + 1) + j.val) := by congr 1; omega
              _ = 2 ^ (b - j.val - 1 + 1) * 2 ^ j.val := pow_add _ _ _
              _ = 2 * 2 ^ (b - j.val - 1) * 2 ^ j.val := by rw [pow_succ]; ring
          rw [h2]; ring
        have hdiv : m / 2 ^ j.val = r / 2 ^ j.val + 2 * (2 ^ (b - j.val - 1) * q) := by
          conv_lhs => rw [← hqr, hpow]
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val)]
          ring
        simp [hdiv, Nat.add_mul_mod_self_left]
      rw [hlow, ih_right r hrlt]
      have hbit : mqFromIdx (b + 1) m (Fin.last b) = decide (q = 1) := by
        unfold mqFromIdx
        simp only [Fin.val_last]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hqmod : q % 2 = q := Nat.mod_eq_of_lt hqlt
        simp [hqmod, q]
      rw [hbit]
      interval_cases q <;> simp at hqr ⊢ <;> omega
    exact ⟨hlt, hleft, hright⟩

/-- The sign-flip map τ_σ on (Fin b → Bool) → ℤ multiplying each basis coordinate I by the sign
character mqSign b σ I. -/
noncomputable def mqTau : ∀ (b : ℕ), (Fin b → Bool) → ((Fin b → Bool) → ℤ) → (Fin b → Bool) → ℤ :=
  fun (b : ℕ) (σ : Fin b → Bool) (α : (Fin b → Bool) → ℤ) (I : Fin b → Bool) =>
      mqSign b σ I * α I

/-- Proves that mqMul and mqOne satisfy commutativity, associativity, left and right identity,
distributivity, scalar compatibility, and the basis multiplication formula e_I * e_J = mqWeight(I,
J) * e_{I ⊕ J}. -/
theorem mqMul_ring_laws :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (mqOne b (mqEmpty b) = (1 : ℤ) ∧ ∀ (K : Fin b → Bool), K ≠ mqEmpty b →
      mqOne b K = (0 : ℤ)) ∧ (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) →
      ℤ), mqMul b n α β = mqMul b n β α) ∧ (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) → ℤ),
      ∀ (γ : (Fin b → Bool) → ℤ), mqMul b n (mqMul b n α β) γ = mqMul b n α (mqMul b n β γ)) ∧
      (∀ (α : (Fin b → Bool) → ℤ), mqMul b n (mqOne b) α = α) ∧ (∀ (α : (Fin b → Bool) →
      ℤ), mqMul b n α (mqOne b) = α) ∧ (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) → ℤ),
      ∀ (γ : (Fin b → Bool) → ℤ), mqMul b n α (fun (I : Fin b → Bool) => β I + γ I) = (fun (I : Fin b →
      Bool) => mqMul b n α β I + mqMul b n α γ I)) ∧ (∀ (c : ℤ), ∀ (α : (Fin b → Bool) → ℤ),
      ∀ (β : (Fin b → Bool) → ℤ), mqMul b n (fun (I : Fin b → Bool) => c * α I) β = (fun (I : Fin b →
      Bool) => c * mqMul b n α β I)) ∧ (∀ (I : Fin b → Bool), ∀ (J : Fin b → Bool), ∀ (eI : (Fin b →
      Bool) → ℤ), (eI I = (1 : ℤ) ∧ (∀ (K : Fin b → Bool), K ≠ I → eI K = (0 : ℤ))) → ∀ (eJ : (Fin b →
      Bool) → ℤ), (eJ J = (1 : ℤ) ∧ (∀ (K : Fin b → Bool), K ≠ J → eJ K = (0 : ℤ))) → ∀ (K : Fin b →
      Bool), (K = mqXor b I J → mqMul b n eI eJ K = mqWeight b n I J) ∧ (K ≠ mqXor b I J →
      mqMul b n eI eJ K = (0 : ℤ))) := by
  intro b n
  have hxor_comm : ∀ (I J : Fin b → Bool), mqXor b I J = mqXor b J I := by
    intro I J; funext i; exact Bool.xor_comm (I i) (J i)
  have hxor_assoc : ∀ (I J K : Fin b → Bool), mqXor b (mqXor b I J) K = mqXor b I (mqXor b J K) := by
    intro I J K; funext i; exact Bool.xor_assoc (I i) (J i) (K i)
  have hxor_self : ∀ (I : Fin b → Bool), mqXor b I I = mqEmpty b := by
    intro I; funext i; exact Bool.xor_self (I i)
  have hxor_empty_left : ∀ (I : Fin b → Bool), mqXor b (mqEmpty b) I = I := by
    intro I; funext i; exact Bool.false_xor (I i)
  have hxor_invol : ∀ (I K : Fin b → Bool), mqXor b (mqXor b I K) K = I := by
    intro I K; funext i; simp only [mqXor]; cases I i <;> cases K i <;> rfl
  have hw_comm : ∀ (I J : Fin b → Bool), mqWeight b n I J = mqWeight b n J I := by
    intro I J
    unfold mqWeight
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Bool.and_comm]
  have hw_empty_left : ∀ (J : Fin b → Bool), mqWeight b n (mqEmpty b) J = 1 := by
    intro J
    simp [mqWeight, mqEmpty]
  have hw_cocycle : ∀ (I J K : Fin b → Bool),
      mqWeight b n I J * mqWeight b n (mqXor b I J) K =
        mqWeight b n J K * mqWeight b n I (mqXor b J K) := by
    intro I J K
    unfold mqWeight mqXor
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases I i <;> cases J i <;> cases K i <;> simp
  have hone : mqOne b (mqEmpty b) = 1 ∧ ∀ (K : Fin b → Bool), K ≠ mqEmpty b → mqOne b K = 0 := by
    constructor
    · simp [mqOne, mqEmpty]
    · intro K hK
      have hex : ∃ (i : Fin b), K i = Bool.true := by
        by_contra hnone
        push Not at hnone
        apply hK
        funext i
        cases hKi : K i
        · rfl
        · exfalso; exact hnone i hKi
      rcases hex with ⟨i, hi⟩
      unfold mqOne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  have hcomm : ∀ (α β : (Fin b → Bool) → ℤ), mqMul b n α β = mqMul b n β α := by
    intro α β
    funext K
    unfold mqMul
    let e : (Fin b → Bool) ≃ (Fin b → Bool) :=
      { toFun := fun I => mqXor b I K
        invFun := fun I => mqXor b I K
        left_inv := fun I => hxor_invol I K
        right_inv := fun I => hxor_invol I K }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    have h1 : mqXor b (mqXor b I K) K = I := hxor_invol I K
    simp only [e, Equiv.coe_fn_mk, h1]
    rw [hw_comm (mqXor b I K) I]
    ring
  have hassoc : ∀ (α β γ : (Fin b → Bool) → ℤ),
      mqMul b n (mqMul b n α β) γ = mqMul b n α (mqMul b n β γ) := by
    intro α β γ
    funext L
    simp only [mqMul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hL :
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun M => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => α I * β (mqXor b I M) * mqWeight b n I (mqXor b I M) *
              γ (mqXor b M L) * mqWeight b n M (mqXor b M L))) =
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => α I * β J * γ (mqXor b (mqXor b I J) L) *
              (mqWeight b n I J * mqWeight b n (mqXor b I J) (mqXor b (mqXor b I J) L)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      let eI : (Fin b → Bool) ≃ (Fin b → Bool) :=
        { toFun := fun J => mqXor b I J
          invFun := fun M => mqXor b I M
          left_inv := fun J => by funext i; simp only [mqXor]; cases I i <;> cases J i <;> rfl
          right_inv := fun M => by funext i; simp only [mqXor]; cases I i <;> cases M i <;> rfl }
      rw [← Equiv.sum_comp eI]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      have h1 : mqXor b I (mqXor b I J) = J := by
        funext i; simp only [mqXor]; cases I i <;> cases J i <;> rfl
      simp only [eI, Equiv.coe_fn_mk, h1]
      ring
    have hR :
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => α I * (β J * γ (mqXor b J (mqXor b I L)) *
              mqWeight b n J (mqXor b J (mqXor b I L))) * mqWeight b n I (mqXor b I L))) =
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => α I * β J * γ (mqXor b (mqXor b I J) L) *
              (mqWeight b n J (mqXor b (mqXor b I J) L) *
                mqWeight b n I (mqXor b J (mqXor b (mqXor b I J) L))))) := by
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      have h1 : mqXor b J (mqXor b I L) = mqXor b (mqXor b I J) L := by
        funext i; simp only [mqXor]; cases I i <;> cases J i <;> cases L i <;> rfl
      have h2 : mqXor b J (mqXor b (mqXor b I J) L) = mqXor b I L := by
        funext i; simp only [mqXor]; cases I i <;> cases J i <;> cases L i <;> rfl
      rw [h1, h2]
      ring
    -- Match the LHS and RHS after pushing `mul_assoc` inside the sums.
    have hL' :
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => (α J * β (mqXor b J I) * mqWeight b n J (mqXor b J I) * γ (mqXor b I L)) *
              mqWeight b n I (mqXor b I L))) =
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => α I * β J * γ (mqXor b (mqXor b I J) L) *
              (mqWeight b n I J * mqWeight b n (mqXor b I J) (mqXor b (mqXor b I J) L)))) := by
      simpa [mul_assoc] using hL
    have hR' :
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => α I * (β J * γ (mqXor b J (mqXor b I L)) *
              mqWeight b n J (mqXor b J (mqXor b I L))) * mqWeight b n I (mqXor b I L))) =
        Finset.sum (Finset.univ : Finset (Fin b → Bool))
          (fun I => Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun J => α I * β J * γ (mqXor b (mqXor b I J) L) *
              (mqWeight b n I J * mqWeight b n (mqXor b I J) (mqXor b (mqXor b I J) L)))) := by
      rw [hR]
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      rw [hw_cocycle I J (mqXor b (mqXor b I J) L)]
    simpa [Finset.sum_mul, Finset.mul_sum] using hL'.trans hR'.symm
  have hone_left : ∀ (α : (Fin b → Bool) → ℤ), mqMul b n (mqOne b) α = α := by
    intro α
    funext K
    unfold mqMul
    rw [Finset.sum_eq_single (mqEmpty b)]
    · rw [hone.1, hxor_empty_left, hw_empty_left]
      ring
    · intro I _ hIne
      rw [hone.2 I hIne]
      ring
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  have hone_right : ∀ (α : (Fin b → Bool) → ℤ), mqMul b n α (mqOne b) = α := by
    intro α
    rw [hcomm, hone_left]
  have hdistrib : ∀ (α β γ : (Fin b → Bool) → ℤ),
      mqMul b n α (fun I => β I + γ I) = fun I => mqMul b n α β I + mqMul b n α γ I := by
    intro α β γ
    funext K
    unfold mqMul
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    ring
  have hsmul : ∀ (c : ℤ), ∀ (α β : (Fin b → Bool) → ℤ),
      mqMul b n (fun I => c * α I) β = fun I => c * mqMul b n α β I := by
    intro c α β
    funext K
    unfold mqMul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    ring
  have hbasis : ∀ (I J : Fin b → Bool),
      ∀ (eI : (Fin b → Bool) → ℤ), (eI I = 1 ∧ ∀ (K : Fin b → Bool), K ≠ I → eI K = 0) →
      ∀ (eJ : (Fin b → Bool) → ℤ), (eJ J = 1 ∧ ∀ (K : Fin b → Bool), K ≠ J → eJ K = 0) →
      ∀ (K : Fin b → Bool),
        (K = mqXor b I J → mqMul b n eI eJ K = mqWeight b n I J) ∧
        (K ≠ mqXor b I J → mqMul b n eI eJ K = 0) := by
    intro I J eI heI eJ heJ K
    have hval : mqMul b n eI eJ K = eJ (mqXor b I K) * mqWeight b n I (mqXor b I K) := by
      unfold mqMul
      rw [Finset.sum_eq_single I]
      · rw [heI.1, one_mul]
      · intro I' _ hI'
        rw [heI.2 I' hI']
        ring
      · intro habs
        exact False.elim (habs (Finset.mem_univ _))
    constructor
    · intro hK
      have hIK : mqXor b I K = J := by
        rw [hK]; funext i; simp only [mqXor]; cases I i <;> cases J i <;> rfl
      rw [hval, hIK, heJ.1, one_mul]
    · intro hK
      have hIK : mqXor b I K ≠ J := by
        intro heq
        apply hK
        rw [← heq]
        funext i; simp only [mqXor]; cases I i <;> cases K i <;> rfl
      rw [hval, heJ.2 _ hIK, zero_mul]
  exact ⟨hone, hcomm, hassoc, hone_left, hone_right, hdistrib, hsmul, hbasis⟩

/-- The conjugate product ∏_{σ ∈ {0,1}^b} τ_σ(α) in the concrete multiquadratic order, computed by
folding mqMul over all 2^b sign flips. -/
noncomputable def mqNormElem : ∀ (b : ℕ), (Fin b → ℕ) → ((Fin b → Bool) → ℤ) → (Fin b → Bool) → ℤ :=
  fun (b : ℕ) (n : Fin b → ℕ) (α : (Fin b → Bool) → ℤ) =>
      List.foldl (mqMul b n) (mqOne b)
        (List.map (fun (m : Fin ((2 : ℕ) ^ b)) => mqTau b (mqFromIdx b (Fin.val m)) α)
          (List.finRange ((2 : ℕ) ^ b)))

/-- Establishes initial-value factoring, permutation invariance, zipWith multiplicativity, and
factor extraction for List.foldl (mqMul b n). -/
theorem mqFoldl_props :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (init : (Fin b → Bool) → ℤ), ∀ (l : List ((Fin b → Bool) →
      ℤ)), List.foldl (mqMul b n) init l = mqMul b n init (List.foldl (mqMul b n) (mqOne b) l)) ∧
      (∀ (init : (Fin b → Bool) → ℤ), ∀ (l₁ : List ((Fin b → Bool) → ℤ)), ∀ (l₂ : List ((Fin b → Bool) →
      ℤ)), List.Perm l₁ l₂ → List.foldl (mqMul b n) init l₁ = List.foldl (mqMul b n) init l₂) ∧
      (∀ (l₁ : List ((Fin b → Bool) → ℤ)), ∀ (l₂ : List ((Fin b → Bool) →
      ℤ)), List.length l₁ = List.length l₂ → List.foldl (mqMul b n) (mqOne b) (List.zipWith
      (mqMul b n) l₁ l₂) = mqMul b n (List.foldl (mqMul b n) (mqOne b) l₁) (List.foldl (mqMul b n)
      (mqOne b) l₂)) ∧ (∀ (a : (Fin b → Bool) → ℤ), ∀ (l : List ((Fin b → Bool) → ℤ)), a ∈ l →
      ∃ (rest : (Fin b → Bool) → ℤ), mqMul b n a rest = List.foldl (mqMul b n) (mqOne b) l) := by
  intro b n
  have hring := mqMul_ring_laws b n
  rcases hring with ⟨_, hcomm, hassoc, hone_left, hone_right, _, _, _⟩
  have hinit : ∀ (l : List ((Fin b → Bool) → ℤ)), ∀ (init : (Fin b → Bool) → ℤ),
      List.foldl (mqMul b n) init l = mqMul b n init (List.foldl (mqMul b n) (mqOne b) l) := by
    intro l
    induction l with
    | nil =>
      intro init
      simp [hone_right]
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (mqMul b n init x), ih (mqMul b n (mqOne b) x), hone_left, hassoc]
  have hperm : ∀ (l₁ l₂ : List ((Fin b → Bool) → ℤ)), List.Perm l₁ l₂ →
      ∀ (init : (Fin b → Bool) → ℤ),
        List.foldl (mqMul b n) init l₁ = List.foldl (mqMul b n) init l₂ := by
    intro l₁ l₂ hp
    induction hp with
    | nil => intro init; rfl
    | cons x _ ih =>
      intro init
      simp only [List.foldl_cons]
      exact ih (mqMul b n init x)
    | swap x y l =>
      intro init
      simp only [List.foldl_cons]
      have hxy : mqMul b n (mqMul b n init y) x = mqMul b n (mqMul b n init x) y := by
        rw [hassoc, hassoc, hcomm y x]
      rw [hxy]
    | trans _ _ ih1 ih2 =>
      intro init
      exact (ih1 init).trans (ih2 init)
  have hzip : ∀ (l₁ l₂ : List ((Fin b → Bool) → ℤ)), List.length l₁ = List.length l₂ →
      List.foldl (mqMul b n) (mqOne b) (List.zipWith (mqMul b n) l₁ l₂) =
        mqMul b n (List.foldl (mqMul b n) (mqOne b) l₁) (List.foldl (mqMul b n) (mqOne b) l₂) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl
      cases l₂ with
      | nil => simp [hone_left]
      | cons _ _ => simp at hl
    | cons x xs ih =>
      intro l₂ hl
      cases l₂ with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.zipWith_cons_cons, List.foldl_cons, hone_left]
        rw [hinit (List.zipWith (mqMul b n) xs ys) (mqMul b n x y), ih ys hl]
        rw [hinit xs x, hinit ys y]
        -- (x * y) * (A * B) = (x * A) * (y * B)
        set A := List.foldl (mqMul b n) (mqOne b) xs
        set B := List.foldl (mqMul b n) (mqOne b) ys
        calc mqMul b n (mqMul b n x y) (mqMul b n A B)
            = mqMul b n x (mqMul b n y (mqMul b n A B)) := hassoc x y (mqMul b n A B)
          _ = mqMul b n x (mqMul b n (mqMul b n y A) B) := by rw [← hassoc y A B]
          _ = mqMul b n x (mqMul b n (mqMul b n A y) B) := by rw [hcomm y A]
          _ = mqMul b n x (mqMul b n A (mqMul b n y B)) := by rw [hassoc A y B]
          _ = mqMul b n (mqMul b n x A) (mqMul b n y B) := (hassoc x A (mqMul b n y B)).symm
  have hmem : ∀ (a : (Fin b → Bool) → ℤ), ∀ (l : List ((Fin b → Bool) → ℤ)), a ∈ l →
      ∃ (rest : (Fin b → Bool) → ℤ), mqMul b n a rest = List.foldl (mqMul b n) (mqOne b) l := by
    intro a l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | hxs
      · refine ⟨List.foldl (mqMul b n) (mqOne b) xs, ?_⟩
        simp only [List.foldl_cons, hone_left]
        rw [hinit xs a]
      · rcases ih hxs with ⟨rest, hrest⟩
        refine ⟨mqMul b n x rest, ?_⟩
        simp only [List.foldl_cons, hone_left]
        rw [hinit xs x, ← hrest, ← hassoc, hcomm a x, hassoc]
  exact ⟨fun init l => hinit l init, fun init l₁ l₂ hp => hperm l₁ l₂ hp init, hzip, hmem⟩

/-- Proves the multiplicativity and composition laws for mqSign and shows that each mqTau b σ is an
involutive ring automorphism of the concrete multiquadratic order. -/
theorem mqTau_props :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (σ : Fin b → Bool), mqSign b σ (mqEmpty b) = (1 : ℤ)) ∧
      (∀ (σ : Fin b → Bool), ∀ (I : Fin b → Bool), ∀ (J : Fin b →
      Bool), mqSign b σ I * mqSign b σ J = mqSign b σ (mqXor b I J)) ∧ (∀ (σ : Fin b → Bool),
      ∀ (I : Fin b → Bool), mqSign b σ I * mqSign b σ I = (1 : ℤ)) ∧ (∀ (I : Fin b →
      Bool), mqSign b (fun _ => Bool.true) I = (1 : ℤ)) ∧ (∀ (ρ : Fin b → Bool),
      ∀ (σ : Fin b → Bool), ∀ (I : Fin b → Bool), mqSign b ρ I * mqSign b σ I =
      mqSign b (fun (i : Fin b) => Bool.not (Bool.xor (ρ i) (σ i))) I) ∧ (∀ (σ : Fin b →
      Bool), mqTau b σ (mqOne b) = mqOne b ∧ (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) →
      ℤ), mqTau b σ (fun (I : Fin b → Bool) => α I + β I) = (fun (I : Fin b →
      Bool) => mqTau b σ α I + mqTau b σ β I) ∧ mqTau b σ (mqMul b n α β) =
      mqMul b n (mqTau b σ α) (mqTau b σ β)) ∧ (∀ (α : (Fin b → Bool) →
      ℤ), mqTau b σ (mqTau b σ α) = α)) ∧ (∀ (α : (Fin b → Bool) →
      ℤ), mqTau b (fun _ => Bool.true) α = α) ∧ (∀ (ρ : Fin b → Bool), ∀ (σ : Fin b → Bool),
      ∀ (α : (Fin b → Bool) → ℤ), mqTau b ρ (mqTau b σ α) = mqTau b (fun (i : Fin b) =>
      Bool.not (Bool.xor (ρ i) (σ i))) α) := by
  intro b n
  have hs_empty : ∀ (σ : Fin b → Bool), mqSign b σ (mqEmpty b) = 1 := by
    intro σ; simp [mqSign, mqEmpty]
  have hs_mul : ∀ (σ I J : Fin b → Bool),
      mqSign b σ I * mqSign b σ J = mqSign b σ (mqXor b I J) := by
    intro σ I J
    unfold mqSign mqXor
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases I i <;> cases J i <;> cases σ i <;> simp [boolSign]
  have hs_sq : ∀ (σ I : Fin b → Bool), mqSign b σ I * mqSign b σ I = 1 := by
    intro σ I
    rw [hs_mul]
    have hxx : mqXor b I I = mqEmpty b := by funext i; exact Bool.xor_self (I i)
    rw [hxx, hs_empty]
  have hs_true : ∀ (I : Fin b → Bool), mqSign b (fun _ => Bool.true) I = 1 := by
    intro I
    unfold mqSign
    refine Finset.prod_eq_one (fun i _ => ?_)
    cases I i <;> simp [boolSign]
  have hs_comp : ∀ (ρ σ I : Fin b → Bool),
      mqSign b ρ I * mqSign b σ I =
        mqSign b (fun i => Bool.not (Bool.xor (ρ i) (σ i))) I := by
    intro ρ σ I
    simp only [mqSign]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases I i <;> cases ρ i <;> cases σ i <;> simp [boolSign]
  have htau : ∀ (σ : Fin b → Bool),
      mqTau b σ (mqOne b) = mqOne b ∧
      (∀ (α β : (Fin b → Bool) → ℤ),
        mqTau b σ (fun I => α I + β I) = (fun I => mqTau b σ α I + mqTau b σ β I) ∧
        mqTau b σ (mqMul b n α β) = mqMul b n (mqTau b σ α) (mqTau b σ β)) ∧
      (∀ (α : (Fin b → Bool) → ℤ), mqTau b σ (mqTau b σ α) = α) := by
    intro σ
    have hone := (mqMul_ring_laws b n).1
    refine ⟨?_, ?_, ?_⟩
    · funext K
      by_cases hK : K = mqEmpty b
      · subst hK; simp [mqTau, hs_empty]
      · simp [mqTau, hone.2 K hK]
    · intro α β
      constructor
      · funext I; simp [mqTau, mul_add]
      · funext K
        simp only [mqTau, mqMul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        have hKeq : mqSign b σ K = mqSign b σ I * mqSign b σ (mqXor b I K) := by
          rw [hs_mul]
          have h1 : mqXor b I (mqXor b I K) = K := by
            funext i; simp only [mqXor]; cases I i <;> cases K i <;> rfl
          rw [h1]
        rw [hKeq]
        ring
    · intro α
      funext I
      simp only [mqTau, ← mul_assoc, hs_sq, one_mul]
  have htau_id : ∀ (α : (Fin b → Bool) → ℤ), mqTau b (fun _ => Bool.true) α = α := by
    intro α; funext I; simp [mqTau, hs_true]
  have htau_comp : ∀ (ρ σ : Fin b → Bool), ∀ (α : (Fin b → Bool) → ℤ),
      mqTau b ρ (mqTau b σ α) =
        mqTau b (fun i => Bool.not (Bool.xor (ρ i) (σ i))) α := by
    intro ρ σ α; funext I
    simp only [mqTau, ← mul_assoc, hs_comp]
  exact ⟨hs_empty, hs_mul, hs_sq, hs_true, hs_comp, htau, htau_id, htau_comp⟩

/-- The integer Galois norm of an element α in the concrete multiquadratic order, given by the
empty-mask coordinate of its conjugate product. -/
noncomputable def mqNorm : ∀ (b : ℕ), (Fin b → ℕ) → ((Fin b → Bool) → ℤ) → ℤ :=
  fun (b : ℕ) (n : Fin b → ℕ) (α : (Fin b → Bool) → ℤ) => mqNormElem b n α (mqEmpty b)

/-- Shows that the conjugate product mqNormElem b n α is invariant under every sign flip and
therefore scalar (equal to mqNorm b n α times mqOne b), yielding norm multiplicativity and an
explicit adjugate. -/
theorem mqNormElem_scalar_and_mult :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (ρ : Fin b → Bool), ∀ (α : (Fin b → Bool) →
      ℤ), mqTau b ρ (mqNormElem b n α) = mqNormElem b n α) ∧ (∀ (α : (Fin b → Bool) →
      ℤ), mqNormElem b n α = (fun (K : Fin b → Bool) => mqNorm b n α * mqOne b K)) ∧
      mqNorm b n (mqOne b) = (1 : ℤ) ∧ (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) →
      ℤ), mqNorm b n (mqMul b n α β) = mqNorm b n α * mqNorm b n β) ∧ (∀ (α : (Fin b → Bool) → ℤ),
      ∃ (adj : (Fin b → Bool) → ℤ), mqMul b n α adj = (fun (K : Fin b →
      Bool) => mqNorm b n α * mqOne b K)) := by
  intro b n
  have hidx := mqIdx_bijection b
  have hring := mqMul_ring_laws b n
  have htau := mqTau_props b n
  have hfold := mqFoldl_props b n
  have hinv : ∀ (ρ : Fin b → Bool), ∀ (α : (Fin b → Bool) → ℤ),
      mqTau b ρ (mqNormElem b n α) = mqNormElem b n α := by
    intro ρ α
    unfold mqNormElem
    have hhom : ∀ (l : List ((Fin b → Bool) → ℤ)) (init : (Fin b → Bool) → ℤ),
        mqTau b ρ (List.foldl (mqMul b n) init l) =
          List.foldl (mqMul b n) (mqTau b ρ init) (List.map (mqTau b ρ) l) := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons]
        rw [ih, ((htau.2.2.2.2.2.1 ρ).2.1 init x).2]
    rw [hhom, (htau.2.2.2.2.2.1 ρ).1]
    -- Reorder the mapped list via the XNOR bijection on Fin (2 ^ b).
    let f : Fin (2 ^ b) → Fin (2 ^ b) := fun m =>
      Fin.mk (mqToIdx b (fun i => Bool.not (Bool.xor (ρ i) (mqFromIdx b m.val i))))
        (hidx.1 _)
    have hfinvol : ∀ (m : Fin (2 ^ b)), f (f m) = m := by
      intro m
      ext
      simp only [f]
      have h1 : mqFromIdx b (mqToIdx b (fun i => Bool.not (Bool.xor (ρ i) (mqFromIdx b m.val i)))) =
          (fun i => Bool.not (Bool.xor (ρ i) (mqFromIdx b m.val i))) := hidx.2.1 _
      have h2 : (fun i => Bool.not (Bool.xor (ρ i) (Bool.not (Bool.xor (ρ i) (mqFromIdx b m.val i))))) =
          mqFromIdx b m.val := by
        funext i; cases ρ i <;> cases mqFromIdx b m.val i <;> rfl
      rw [h1, h2, hidx.2.2 m.val m.isLt]
    have hfinj : Function.Injective f := Function.LeftInverse.injective hfinvol
    have hperm_fin : List.Perm (List.map f (List.finRange (2 ^ b))) (List.finRange (2 ^ b)) := by
      refine (List.perm_ext_iff_of_nodup
        ((List.nodup_finRange (2 ^ b)).map hfinj) (List.nodup_finRange (2 ^ b))).mpr ?_
      intro m
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨f m, hfinvol m⟩
    have hmap_eq :
        List.map (mqTau b ρ)
          (List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) α) (List.finRange (2 ^ b))) =
        List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) α)
          (List.map f (List.finRange (2 ^ b))) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left (fun m _ => ?_)
      simp only [Function.comp_apply, f, htau.2.2.2.2.2.2.2, hidx.2.1]
    rw [hmap_eq]
    exact hfold.2.1 (mqOne b) _ _ (hperm_fin.map _)
  have hscalar : ∀ (α : (Fin b → Bool) → ℤ),
      mqNormElem b n α = fun K => mqNorm b n α * mqOne b K := by
    intro α
    funext K
    by_cases hK : K = mqEmpty b
    · subst hK
      simp [mqNorm, hring.1.1]
    · rw [hring.1.2 K hK, mul_zero]
      have hex : ∃ (i₀ : Fin b), K i₀ = Bool.true := by
        by_contra hnone
        push Not at hnone
        apply hK
        funext i
        cases hKi : K i
        · rfl
        · exfalso; exact hnone i hKi
      rcases hex with ⟨i₀, hi₀⟩
      let ρ : Fin b → Bool := fun i => if i = i₀ then Bool.false else Bool.true
      have hsign : mqSign b ρ K = -(1 : ℤ) := by
        unfold mqSign
        rw [Finset.prod_eq_single i₀]
        · simp [ρ, hi₀, boolSign]
        · intro i _ hne
          cases K i <;> simp [ρ, hne, boolSign]
        · intro habs
          exact False.elim (habs (Finset.mem_univ _))
      have heq := congrFun (hinv ρ α) K
      simp only [mqTau, hsign, neg_one_mul] at heq
      omega
  have hone_norm : mqNorm b n (mqOne b) = 1 := by
    unfold mqNorm mqNormElem
    have hlist :
        List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) (mqOne b))
          (List.finRange (2 ^ b)) =
        List.replicate (2 ^ b) (mqOne b) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [(htau.2.2.2.2.2.1 _).1]
    rw [hlist]
    have hrep : ∀ (k : ℕ), List.foldl (mqMul b n) (mqOne b) (List.replicate k (mqOne b)) = mqOne b := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.foldl_cons, hring.2.2.2.1, ih]
    rw [hrep (2 ^ b), hring.1.1]
  have hmult : ∀ (α β : (Fin b → Bool) → ℤ),
      mqNorm b n (mqMul b n α β) = mqNorm b n α * mqNorm b n β := by
    intro α β
    have helem : mqNormElem b n (mqMul b n α β) = mqMul b n (mqNormElem b n α) (mqNormElem b n β) := by
      unfold mqNormElem
      have hzip_eq :
          List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) (mqMul b n α β))
            (List.finRange (2 ^ b)) =
          List.zipWith (mqMul b n)
            (List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) α)
              (List.finRange (2 ^ b)))
            (List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) β)
              (List.finRange (2 ^ b))) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp [((htau.2.2.2.2.2.1 _).2.1 α β).2]
      rw [hzip_eq]
      exact hfold.2.2.1 _ _ (by simp)
    have h1 := congrFun helem (mqEmpty b)
    rw [hscalar α, hscalar β] at h1
    have h2 : mqMul b n (fun K => mqNorm b n α * mqOne b K)
        (fun K => mqNorm b n β * mqOne b K) (mqEmpty b) =
        mqNorm b n α * mqNorm b n β := by
      rw [hring.2.2.2.2.2.2.1 (mqNorm b n α) (mqOne b), hring.2.2.2.1]
      simp [hring.1.1]
    change mqNormElem b n (mqMul b n α β) (mqEmpty b) = mqNorm b n α * mqNorm b n β
    rw [h1, h2]
  have hadj : ∀ (α : (Fin b → Bool) → ℤ),
      ∃ (adj : (Fin b → Bool) → ℤ),
        mqMul b n α adj = fun K => mqNorm b n α * mqOne b K := by
    intro α
    let m1 : Fin (2 ^ b) := Fin.mk (mqToIdx b (fun _ => Bool.true)) (hidx.1 _)
    have hmem : α ∈ List.map (fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) α)
        (List.finRange (2 ^ b)) := by
      rw [List.mem_map]
      refine ⟨m1, List.mem_finRange m1, ?_⟩
      simp only [m1, hidx.2.1, htau.2.2.2.2.2.2.1]
    rcases hfold.2.2.2 α _ hmem with ⟨rest, hrest⟩
    exact ⟨rest, hrest.trans (hscalar α)⟩
  exact ⟨hinv, hscalar, hone_norm, hmult, hadj⟩

/-- Proves that mqRealEmbed is a ring homomorphism into ℝ, equates mqNorm b n α to the product of
the 2^b conjugate real embeddings, shows mqRealConst b n ≥ 1, and bounds |mqNorm b n α| ≤
(mqRealConst b n * B)^(2^b). -/
theorem mqRealEmbed_props :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), mqRealEmbed b n (mqOne b) = (1 : ℝ) ∧ (∀ (α : (Fin b → Bool) → ℤ),
      ∀ (β : (Fin b → Bool) → ℤ), mqRealEmbed b n (fun (I : Fin b →
      Bool) => α I + β I) = mqRealEmbed b n α + mqRealEmbed b n β) ∧ (∀ (c : ℤ), ∀ (α : (Fin b → Bool) →
      ℤ), mqRealEmbed b n (fun (I : Fin b → Bool) => c * α I) = ((c : ℤ) : ℝ) * mqRealEmbed b n α) ∧
      (∀ (α : (Fin b → Bool) → ℤ), ∀ (β : (Fin b → Bool) →
      ℤ), mqRealEmbed b n (mqMul b n α β) = mqRealEmbed b n α * mqRealEmbed b n β) ∧ (∀ (α : (Fin b →
      Bool) → ℤ), ((mqNorm b n α : ℤ) : ℝ) = Finset.prod (Finset.univ : Finset (Fin b →
      Bool)) (fun (σ : Fin b → Bool) => mqRealEmbed b n (mqTau b σ α))) ∧ (1 : ℝ) ≤ mqRealConst b n ∧
      (∀ (α : (Fin b → Bool) → ℤ), ∀ (B : ℝ), (0 : ℝ) ≤ B → (∀ (I : Fin b →
      Bool), abs ((α I : ℤ) : ℝ) ≤ B) → abs ((mqNorm b n α : ℤ) : ℝ) ≤
      (mqRealConst b n * B) ^ ((2 : ℕ) ^ b)) := by
  intro b n
  have hring := mqMul_ring_laws b n
  have hidx := mqIdx_bijection b
  have hnorm := mqNormElem_scalar_and_mult b n
  have hsub_empty : mqSubprod b n (mqEmpty b) = 1 := by
    simp [mqSubprod, mqEmpty]
  have hsqrt_mul : ∀ (I J : Fin b → Bool),
      Real.sqrt ((mqSubprod b n I : ℕ) : ℝ) * Real.sqrt ((mqSubprod b n J : ℕ) : ℝ) =
        ((mqWeight b n I J : ℤ) : ℝ) * Real.sqrt ((mqSubprod b n (mqXor b I J) : ℕ) : ℝ) := by
    intro I J
    have hw_nonneg : (0 : ℝ) ≤ ((mqWeight b n I J : ℤ) : ℝ) := by
      unfold mqWeight
      push_cast
      refine Finset.prod_nonneg (fun i _ => ?_)
      cases Bool.and (I i) (J i) <;> simp
    have hprod_eq :
        ((mqSubprod b n I : ℕ) : ℝ) * ((mqSubprod b n J : ℕ) : ℝ) =
          ((mqWeight b n I J : ℤ) : ℝ) ^ 2 * ((mqSubprod b n (mqXor b I J) : ℕ) : ℝ) := by
      unfold mqSubprod mqWeight mqXor
      push_cast
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      cases I i <;> cases J i <;> simp [sq]
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), hprod_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hw_nonneg]
  have hone : mqRealEmbed b n (mqOne b) = 1 := by
    unfold mqRealEmbed
    rw [Finset.sum_eq_single (mqEmpty b)]
    · rw [hring.1.1, hsub_empty]; simp
    · intro I _ hIne
      rw [hring.1.2 I hIne]; simp
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hadd : ∀ (α β : (Fin b → Bool) → ℤ),
      mqRealEmbed b n (fun I => α I + β I) = mqRealEmbed b n α + mqRealEmbed b n β := by
    intro α β
    unfold mqRealEmbed
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    push_cast; ring
  have hsmul : ∀ (c : ℤ), ∀ (α : (Fin b → Bool) → ℤ),
      mqRealEmbed b n (fun I => c * α I) = ((c : ℤ) : ℝ) * mqRealEmbed b n α := by
    intro c α
    unfold mqRealEmbed
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    push_cast; ring
  have hmul : ∀ (α β : (Fin b → Bool) → ℤ),
      mqRealEmbed b n (mqMul b n α β) = mqRealEmbed b n α * mqRealEmbed b n β := by
    intro α β
    unfold mqRealEmbed mqMul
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
    have hsq := hsqrt_mul I J
    calc ((α I : ℝ) * (β J : ℝ) * (mqWeight b n I J : ℝ)) *
            Real.sqrt ((mqSubprod b n (mqXor b I J) : ℕ) : ℝ)
        = (α I : ℝ) * (β J : ℝ) *
            ((mqWeight b n I J : ℝ) * Real.sqrt ((mqSubprod b n (mqXor b I J) : ℕ) : ℝ)) := by ring
      _ = (α I : ℝ) * (β J : ℝ) *
            (Real.sqrt ((mqSubprod b n I : ℕ) : ℝ) * Real.sqrt ((mqSubprod b n J : ℕ) : ℝ)) := by
          rw [← hsq]
      _ = ((α I : ℝ) * Real.sqrt ((mqSubprod b n I : ℕ) : ℝ)) *
            ((β J : ℝ) * Real.sqrt ((mqSubprod b n J : ℕ) : ℝ)) := by ring
  have hnorm_prod : ∀ (α : (Fin b → Bool) → ℤ),
      ((mqNorm b n α : ℤ) : ℝ) =
        Finset.prod (Finset.univ : Finset (Fin b → Bool))
          (fun σ => mqRealEmbed b n (mqTau b σ α)) := by
    intro α
    have h1 : mqRealEmbed b n (mqNormElem b n α) = ((mqNorm b n α : ℤ) : ℝ) := by
      rw [hnorm.2.1 α, hsmul, hone, mul_one]
    rw [← h1]
    unfold mqNormElem
    have hhom : ∀ (l : List ((Fin b → Bool) → ℤ)) (init : (Fin b → Bool) → ℤ),
        mqRealEmbed b n (List.foldl (mqMul b n) init l) =
          mqRealEmbed b n init * (List.map (mqRealEmbed b n) l).prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih, hmul, mul_assoc]
    rw [hhom, hone, one_mul, List.map_map]
    -- Convert List.prod over List.finRange (2 ^ b) to Finset.prod over Fin b → Bool.
    have hlist_fin :
        (List.map (mqRealEmbed b n ∘ fun (m : Fin (2 ^ b)) => mqTau b (mqFromIdx b m.val) α)
          (List.finRange (2 ^ b))).prod =
        Finset.prod (Finset.univ : Finset (Fin (2 ^ b)))
          (fun m => mqRealEmbed b n (mqTau b (mqFromIdx b m.val) α)) := by
      rw [Fin.univ_def]
      rfl
    rw [hlist_fin]
    let e : Fin (2 ^ b) ≃ (Fin b → Bool) :=
      { toFun := fun m => mqFromIdx b m.val
        invFun := fun σ => Fin.mk (mqToIdx b σ) (hidx.1 σ)
        left_inv := fun m => by ext; exact hidx.2.2 m.val m.isLt
        right_inv := fun σ => hidx.2.1 σ }
    exact Fintype.prod_equiv e _ _ (fun m => rfl)
  have hC0 : (1 : ℝ) ≤ mqRealConst b n := by
    unfold mqRealConst
    have hmem : mqEmpty b ∈ (Finset.univ : Finset (Fin b → Bool)) := Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun (I : Fin b → Bool) => Real.sqrt ((mqSubprod b n I : ℕ) : ℝ))
      (fun I _ => Real.sqrt_nonneg _) hmem
    rw [hsub_empty] at hle
    simpa using hle
  have hbound : ∀ (α : (Fin b → Bool) → ℤ), ∀ (B : ℝ), 0 ≤ B →
      (∀ (I : Fin b → Bool), abs ((α I : ℤ) : ℝ) ≤ B) →
      abs ((mqNorm b n α : ℤ) : ℝ) ≤ (mqRealConst b n * B) ^ (2 ^ b) := by
    intro α B hB hα
    rw [hnorm_prod α, Finset.abs_prod]
    have hcard : Fintype.card (Fin b → Bool) = 2 ^ b := by simp
    have hpow : (mqRealConst b n * B) ^ (2 ^ b) =
        Finset.prod (Finset.univ : Finset (Fin b → Bool)) (fun _ => mqRealConst b n * B) := by
      rw [Finset.prod_const, Finset.card_univ, hcard]
    rw [hpow]
    have hprod_le : ∀ (s : Finset (Fin b → Bool)) (f g : (Fin b → Bool) → ℝ),
        (∀ σ ∈ s, 0 ≤ f σ) → (∀ σ ∈ s, f σ ≤ g σ) →
        Finset.prod s f ≤ Finset.prod s g := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hf0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
        have hfg0 : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
        have hs0 : 0 ≤ Finset.prod s f :=
          Finset.prod_nonneg (fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ))
        have hih := ih (fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ))
          (fun σ hσ => hfg σ (Finset.mem_insert_of_mem hσ))
        exact mul_le_mul hfg0 hih hs0 (le_trans hf0 hfg0)
    refine hprod_le _ _ _ (fun σ _ => abs_nonneg _) (fun σ _ => ?_)
    unfold mqRealEmbed mqTau
    calc abs (Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => ((mqSign b σ I * α I : ℤ) : ℝ) * Real.sqrt ((mqSubprod b n I : ℕ) : ℝ)))
        ≤ Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => abs (((mqSign b σ I * α I : ℤ) : ℝ) *
              Real.sqrt ((mqSubprod b n I : ℕ) : ℝ))) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Finset.sum (Finset.univ : Finset (Fin b → Bool))
            (fun I => B * Real.sqrt ((mqSubprod b n I : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum (fun I _ => ?_)
          rw [Int.cast_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hsign_abs : abs ((mqSign b σ I : ℤ) : ℝ) = 1 := by
            have hsq : ((mqSign b σ I : ℤ) : ℝ) ^ 2 = 1 := by
              have h1 := (mqTau_props b n).2.2.1 σ I
              have h2 : ((mqSign b σ I : ℤ) : ℝ) * ((mqSign b σ I : ℤ) : ℝ) = 1 := by
                exact_mod_cast h1
              linarith
            have hsq2 : (abs ((mqSign b σ I : ℤ) : ℝ)) ^ 2 = 1 := by
              rw [sq_abs, hsq]
            nlinarith [abs_nonneg ((mqSign b σ I : ℤ) : ℝ)]
          rw [hsign_abs, one_mul]
          exact mul_le_mul_of_nonneg_right (hα I) (Real.sqrt_nonneg _)
      _ = mqRealConst b n * B := by
          unfold mqRealConst
          rw [← Finset.mul_sum, mul_comm]
  exact ⟨hone, hadd, hsmul, hmul, hnorm_prod, hC0, hbound⟩

/-- Proves by induction on b that when no nonempty subproduct of n : Fin b → ℕ is a perfect square,
the real embedding mqRealEmbed b n is injective on (Fin b → Bool) → ℤ. -/
theorem mqRealEmbed_injective :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (α : (Fin b → Bool) → ℤ), mqRealEmbed b n α = (0 : ℝ) → ∀ (I : Fin b →
      Bool), α I = (0 : ℤ) := by
  intro b
  induction b with
  | zero =>
    intro n _ _ α hzero I
    have hI : I = mqEmpty 0 := by funext i; exact Fin.elim0 i
    subst hI
    unfold mqRealEmbed at hzero
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {mqEmpty 0} := by
      ext J
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton] at hzero
    have hsub : mqSubprod 0 n (mqEmpty 0) = 1 := by simp [mqSubprod, mqEmpty]
    rw [hsub] at hzero
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, Int.cast_eq_zero] at hzero
    exact hzero
  | succ b ih =>
    intro n hn_pos hn_indep α hzero
    let n' : Fin b → ℕ := fun i => n (Fin.castSucc i)
    let m : ℕ := n (Fin.last b)
    have hm_pos : 1 ≤ m := hn_pos (Fin.last b)
    have hn'_pos : ∀ (i : Fin b), 1 ≤ n' i := fun i => hn_pos (Fin.castSucc i)
    have hn'_indep : ∀ (I : Fin b → Bool), (∃ (i : Fin b), I i = Bool.true) →
        ¬(∃ (k : ℕ), k ^ 2 = mqSubprod b n' I) := by
      intro I ⟨i₀, hi₀⟩ ⟨k, hk⟩
      let I_ext : Fin (b + 1) → Bool := Fin.snoc I Bool.false
      have hne : ∃ (i : Fin (b + 1)), I_ext i = Bool.true :=
        ⟨Fin.castSucc i₀, by simp [I_ext, hi₀]⟩
      have hsub : mqSubprod (b + 1) n I_ext = mqSubprod b n' I := by
        unfold mqSubprod
        rw [Fin.prod_univ_castSucc]
        simp [I_ext, n']
      exact hn_indep I_ext hne ⟨k, hk.trans hsub.symm⟩
    -- Split α into β (last bit false) and γ (last bit true).
    let β : (Fin b → Bool) → ℤ := fun I => α (Fin.snoc I Bool.false)
    let γ : (Fin b → Bool) → ℤ := fun I => α (Fin.snoc I Bool.true)
    have hsplit_embed :
        mqRealEmbed (b + 1) n α =
          mqRealEmbed b n' β + mqRealEmbed b n' γ * Real.sqrt (m : ℝ) := by
      unfold mqRealEmbed
      let e : (Fin (b + 1) → Bool) ≃ (Fin b → Bool) × Bool :=
        { toFun := fun I => (fun j => I (Fin.castSucc j), I (Fin.last b))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun I => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun p => by
            rcases p with ⟨I, c⟩
            ext j
            · simp
            · simp }
      rw [Fintype.sum_equiv e _
        (fun p => ((α (Fin.snoc p.1 p.2) : ℤ) : ℝ) *
          Real.sqrt ((mqSubprod (b + 1) n (Fin.snoc p.1 p.2) : ℕ) : ℝ))
        (fun I => by
          have h := e.left_inv I
          simp only [e, Equiv.coe_fn_mk] at h ⊢
          rw [h])]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fintype.sum_bool]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl (fun I _ => ?_)
        have hsub : mqSubprod (b + 1) n (Fin.snoc I Bool.false) = mqSubprod b n' I := by
          unfold mqSubprod; rw [Fin.prod_univ_castSucc]; simp [n']
        rw [hsub]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        have hsub : mqSubprod (b + 1) n (Fin.snoc I Bool.true) = mqSubprod b n' I * m := by
          unfold mqSubprod; rw [Fin.prod_univ_castSucc]; simp [n', m]
        rw [hsub, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
    have hγ_zero : ∀ (I : Fin b → Bool), γ I = 0 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨I_nz, hI_nz⟩
      have hring' := mqMul_ring_laws b n'
      have htau' := mqTau_props b n'
      have hnorm' := mqNormElem_scalar_and_mult b n'
      have hreal' := mqRealEmbed_props b n'
      -- Step 1: d = mqNorm b n' γ is nonzero by IH on every conjugate τ_σ(γ).
      set d : ℤ := mqNorm b n' γ
      have hd_ne : d ≠ 0 := by
        intro hd0
        have hprod0 :
            Finset.prod (Finset.univ : Finset (Fin b → Bool))
              (fun σ => mqRealEmbed b n' (mqTau b σ γ)) = 0 := by
          rw [← hreal'.2.2.2.2.1 γ]
          change (d : ℝ) = 0
          rw [hd0]; simp
        rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨σ, _, hσ0⟩
        have hall0 := ih n' hn'_pos hn'_indep (mqTau b σ γ) hσ0 I_nz
        unfold mqTau at hall0
        have hsign_ne : mqSign b σ I_nz ≠ 0 := by
          intro hs0
          have hsq := htau'.2.2.1 σ I_nz
          rw [hs0, zero_mul] at hsq
          omega
        rcases mul_eq_zero.mp hall0 with hs0 | hγ0
        · exact hsign_ne hs0
        · exact hI_nz hγ0
      -- Step 2: Build adjugate γ_adj with γ * γ_adj = d • one', and θ = (-β) * γ_adj.
      rcases hnorm'.2.2.2.2 γ with ⟨γ_adj, hγ_adj⟩
      let negβ : (Fin b → Bool) → ℤ := fun I => -(β I)
      let θ : (Fin b → Bool) → ℤ := mqMul b n' negβ γ_adj
      have hreal_negβ : mqRealEmbed b n' negβ = -(mqRealEmbed b n' β) := by
        have h := hreal'.2.2.1 (-1) β
        simpa [negβ] using h
      have hreal_γadj_mul : mqRealEmbed b n' γ * mqRealEmbed b n' γ_adj = (d : ℝ) := by
        rw [← hreal'.2.2.2.1 γ γ_adj, hγ_adj, hreal'.2.2.1 d (mqOne b), hreal'.1, mul_one]
      have hreal_θ : mqRealEmbed b n' θ = (d : ℝ) * Real.sqrt (m : ℝ) := by
        rw [hreal'.2.2.2.1 negβ γ_adj, hreal_negβ]
        have hβ_eq : mqRealEmbed b n' β = -(mqRealEmbed b n' γ * Real.sqrt (m : ℝ)) := by
          linarith [hsplit_embed, hzero]
        rw [hβ_eq]
        calc -(-(mqRealEmbed b n' γ * Real.sqrt (m : ℝ))) * mqRealEmbed b n' γ_adj
            = (mqRealEmbed b n' γ * mqRealEmbed b n' γ_adj) * Real.sqrt (m : ℝ) := by ring
          _ = (d : ℝ) * Real.sqrt (m : ℝ) := by rw [hreal_γadj_mul]
      -- Step 3: θ^2 = (d^2 * m) • one' via injectivity of mqRealEmbed b n'.
      let rhs_elem : (Fin b → Bool) → ℤ := fun I => (d ^ 2 * (m : ℤ)) * mqOne b I
      have hθ_sq : mqMul b n' θ θ = rhs_elem := by
        let diff : (Fin b → Bool) → ℤ := fun I => mqMul b n' θ θ I + (-1 : ℤ) * rhs_elem I
        have hdiff0 : mqRealEmbed b n' diff = 0 := by
          rw [hreal'.2.1, hreal'.2.2.1 (-1), hreal'.2.2.2.1 θ θ, hreal_θ]
          have hrhs : mqRealEmbed b n' rhs_elem = ((d ^ 2 * (m : ℤ) : ℤ) : ℝ) := by
            rw [hreal'.2.2.1, hreal'.1, mul_one]
          rw [hrhs]
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg m)
          push_cast
          calc (d : ℝ) * Real.sqrt (m : ℝ) * ((d : ℝ) * Real.sqrt (m : ℝ)) + -(1 : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ))
              = (d : ℝ) ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) - (d : ℝ) ^ 2 * (m : ℝ) := by ring
            _ = (d : ℝ) ^ 2 * (m : ℝ) - (d : ℝ) ^ 2 * (m : ℝ) := by rw [hsq]
            _ = 0 := sub_self _
        have hall := ih n' hn'_pos hn'_indep diff hdiff0
        funext I
        have hI := hall I
        simp only [diff] at hI
        omega
      -- Step 4: Every conjugate τ_σ(θ) satisfies τ_σ(θ) = ±θ.
      have hτ_pm : ∀ (σ : Fin b → Bool),
          mqTau b σ θ = θ ∨ mqTau b σ θ = (fun I => -(θ I)) := by
        intro σ
        have hτ_sq : mqMul b n' (mqTau b σ θ) (mqTau b σ θ) = rhs_elem := by
          rw [← ((htau'.2.2.2.2.2.1 σ).2.1 θ θ).2, hθ_sq]
          funext K
          by_cases hK : K = mqEmpty b
          · subst hK; simp [mqTau, rhs_elem, htau'.1]
          · simp [mqTau, rhs_elem, hring'.1.2 K hK]
        have hreal_sq : (mqRealEmbed b n' (mqTau b σ θ)) ^ 2 = (mqRealEmbed b n' θ) ^ 2 := by
          rw [sq, sq, ← hreal'.2.2.2.1, ← hreal'.2.2.2.1, hτ_sq, hθ_sq]
        have hpm_real : mqRealEmbed b n' (mqTau b σ θ) = mqRealEmbed b n' θ ∨
            mqRealEmbed b n' (mqTau b σ θ) = -(mqRealEmbed b n' θ) :=
          sq_eq_sq_iff_eq_or_eq_neg.mp hreal_sq
        rcases hpm_real with hplus | hminus
        · left
          let d1 : (Fin b → Bool) → ℤ := fun I => mqTau b σ θ I + (-1 : ℤ) * θ I
          have hd1 : mqRealEmbed b n' d1 = 0 := by
            rw [hreal'.2.1, hreal'.2.2.1 (-1), hplus]; ring
          funext I
          have hI := ih n' hn'_pos hn'_indep d1 hd1 I
          simp only [d1] at hI; omega
        · right
          let d2 : (Fin b → Bool) → ℤ := fun I => mqTau b σ θ I + θ I
          have hd2 : mqRealEmbed b n' d2 = 0 := by
            rw [hreal'.2.1, hminus]; ring
          funext I
          have hI := ih n' hn'_pos hn'_indep d2 hd2 I
          simp only [d2] at hI; omega
      -- Step 5: θ is supported on a single basis index I₀.
      have hθ_ne : ∃ (I₀ : Fin b → Bool), θ I₀ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hθ0 : θ = fun _ => 0 := funext hnone
        have h0 : mqMul b n' θ θ (mqEmpty b) = 0 := by
          rw [hθ0]; simp [mqMul]
        rw [hθ_sq] at h0
        simp only [rhs_elem, hring'.1.1, mul_one] at h0
        have hm_ne : (m : ℤ) ≠ 0 := by omega
        rcases mul_eq_zero.mp h0 with hd2 | hm0
        · exact hd_ne (eq_zero_of_pow_eq_zero hd2)
        · exact hm_ne hm0
      rcases hθ_ne with ⟨I₀, hI₀⟩
      have hθ_single : ∀ (I₁ : Fin b → Bool), I₁ ≠ I₀ → θ I₁ = 0 := by
        intro I₁ hne
        by_contra hI₁
        have hdiff_coord : ∃ (j₀ : Fin b), I₁ j₀ ≠ I₀ j₀ := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hdiff_coord with ⟨j₀, hj₀⟩
        let σ : Fin b → Bool := fun i => if i = j₀ then Bool.false else Bool.true
        have hsign_eval : ∀ (I : Fin b → Bool),
            mqSign b σ I = cond (I j₀) (-(1 : ℤ)) (1 : ℤ) := by
          intro I
          unfold mqSign
          rw [Finset.prod_eq_single j₀]
          · simp [σ, boolSign]
          · intro i _ hne'
            cases I i <;> simp [σ, hne', boolSign]
          · intro habs; exact False.elim (habs (Finset.mem_univ _))
        have hs0 := hsign_eval I₀
        have hs1 := hsign_eval I₁
        rcases hτ_pm σ with hpos | hneg
        · have e0 := congrFun hpos I₀
          have e1 := congrFun hpos I₁
          simp only [mqTau, hs0, hs1] at e0 e1
          cases h0 : I₀ j₀ <;> cases h1 : I₁ j₀
          · exact hj₀ (h1.trans h0.symm)
          · simp [h1] at e1; omega
          · simp [h0] at e0; omega
          · exact hj₀ (h1.trans h0.symm)
        · have e0 := congrFun hneg I₀
          have e1 := congrFun hneg I₁
          simp only [mqTau, hs0, hs1] at e0 e1
          cases h0 : I₀ j₀ <;> cases h1 : I₁ j₀
          · exact hj₀ (h1.trans h0.symm)
          · simp [h0] at e0; omega
          · simp [h1] at e1; omega
          · exact hj₀ (h1.trans h0.symm)
      -- Step 6: Evaluate θ^2 at mqEmpty b to derive a square subproduct contradiction.
      have hsq_at_empty : mqMul b n' θ θ (mqEmpty b) = (θ I₀) ^ 2 * (mqSubprod b n' I₀ : ℤ) := by
        unfold mqMul
        rw [Finset.sum_eq_single I₀]
        · have hxor0 : mqXor b I₀ (mqEmpty b) = I₀ := by funext i; exact Bool.xor_false (I₀ i)
          have hw_eq : mqWeight b n' I₀ I₀ = (mqSubprod b n' I₀ : ℤ) := by
            unfold mqWeight mqSubprod
            push_cast
            refine Finset.prod_congr rfl (fun i _ => ?_)
            cases I₀ i <;> simp
          rw [hxor0, hw_eq]
          ring
        · intro I _ hIne
          rw [hθ_single I hIne]
          ring
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      have heq_int : d ^ 2 * (m : ℤ) = (θ I₀) ^ 2 * (mqSubprod b n' I₀ : ℤ) := by
        have h1 := congrFun hθ_sq (mqEmpty b)
        rw [hsq_at_empty] at h1
        simp only [rhs_elem, hring'.1.1, mul_one] at h1
        exact h1.symm
      have heq_nat :
          (d.natAbs) ^ 2 * (mqSubprod b n' I₀ * m) =
            ((θ I₀).natAbs * mqSubprod b n' I₀) ^ 2 := by
        have hz :
            (d ^ 2) * ((mqSubprod b n' I₀ : ℤ) * (m : ℤ)) =
              (θ I₀ * (mqSubprod b n' I₀ : ℤ)) ^ 2 := by
          calc (d ^ 2) * ((mqSubprod b n' I₀ : ℤ) * (m : ℤ))
              = (d ^ 2 * (m : ℤ)) * (mqSubprod b n' I₀ : ℤ) := by ring
            _ = ((θ I₀) ^ 2 * (mqSubprod b n' I₀ : ℤ)) * (mqSubprod b n' I₀ : ℤ) := by
                rw [heq_int]
            _ = (θ I₀ * (mqSubprod b n' I₀ : ℤ)) ^ 2 := by ring
        have hnat := congrArg Int.natAbs hz
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hnat
        exact hnat
      have hd_nat_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd_ne
      have hdvd_sq : d.natAbs ^ 2 ∣ ((θ I₀).natAbs * mqSubprod b n' I₀) ^ 2 :=
        ⟨mqSubprod b n' I₀ * m, heq_nat.symm⟩
      have hdvd : d.natAbs ∣ (θ I₀).natAbs * mqSubprod b n' I₀ :=
        (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd_sq
      rcases hdvd with ⟨r, hr⟩
      have hr_sq : r ^ 2 = mqSubprod b n' I₀ * m := by
        rw [hr, mul_pow] at heq_nat
        have hpos2 : 0 < d.natAbs ^ 2 := by positivity
        exact (Nat.mul_left_cancel hpos2 heq_nat).symm
      let I_S : Fin (b + 1) → Bool := Fin.snoc I₀ Bool.true
      have hIS_ne : ∃ (i : Fin (b + 1)), I_S i = Bool.true :=
        ⟨Fin.last b, by simp [I_S]⟩
      have hIS_prod : mqSubprod (b + 1) n I_S = mqSubprod b n' I₀ * m := by
        unfold mqSubprod
        rw [Fin.prod_univ_castSucc]
        simp [I_S, n', m]
      exact hn_indep I_S hIS_ne ⟨r, hr_sq.trans hIS_prod.symm⟩
    -- Since γ = 0, we have mqRealEmbed b n' β = 0, so β = 0 by IH.
    have hγ_embed : mqRealEmbed b n' γ = 0 := by
      unfold mqRealEmbed
      refine Finset.sum_eq_zero (fun I _ => ?_)
      simp [hγ_zero I]
    have hβ_embed : mqRealEmbed b n' β = 0 := by
      rw [hγ_embed, zero_mul, add_zero] at hsplit_embed
      linarith
    have hβ_zero : ∀ (I : Fin b → Bool), β I = 0 := ih n' hn'_pos hn'_indep β hβ_embed
    intro I
    have hsnoc : I = Fin.snoc (fun j => I (Fin.castSucc j)) (I (Fin.last b)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp
    rw [hsnoc]
    cases hlast : I (Fin.last b)
    · exact hβ_zero (fun j => I (Fin.castSucc j))
    · exact hγ_zero (fun j => I (Fin.castSucc j))

/-- Shows that when no nonempty subproduct of n : Fin b → ℕ is a perfect square, every nonzero
element of the concrete multiquadratic order has nonzero integer Galois norm. -/
theorem mqNorm_ne_zero :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (α : (Fin b → Bool) → ℤ), (∃ (I : Fin b → Bool), α I ≠ (0 : ℤ)) → mqNorm b n α ≠ (0 : ℤ) := by
  intro b n hn_pos hn_indep α ⟨I₀, hI₀⟩ hnorm0
  have hreal := mqRealEmbed_props b n
  have htau := mqTau_props b n
  have hprod0 :
      Finset.prod (Finset.univ : Finset (Fin b → Bool))
        (fun σ => mqRealEmbed b n (mqTau b σ α)) = 0 := by
    rw [← hreal.2.2.2.2.1 α, hnorm0]; simp
  rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨σ, _, hσ0⟩
  have hall0 := mqRealEmbed_injective b n hn_pos hn_indep (mqTau b σ α) hσ0 I₀
  unfold mqTau at hall0
  have hsign_ne : mqSign b σ I₀ ≠ 0 := by
    intro hs0
    have hsq := htau.2.2.1 σ I₀
    rw [hs0, zero_mul] at hsq
    omega
  rcases mul_eq_zero.mp hall0 with hs0 | hα0
  · exact hsign_ne hs0
  · exact hI₀ hα0

end Erdos66
