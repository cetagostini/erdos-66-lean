module

public import Mathlib

/-! # Concentration on finite product spaces -/

@[expose] public section

namespace Erdos66

/-- The expectation of a real-valued random variable Y on the finite discrete space Fin N with
weight function w, given by the weighted sum of Y over Fin N. -/
noncomputable def finExp : ∀ (N : ℕ), (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
  fun (N : ℕ) (w : Fin N → ℝ) (Y : Fin N → ℝ) => Finset.sum (Finset.univ : Finset (Fin N)) (fun
    (ω : Fin N) => w ω * Y ω)

/-- The probability of an event E on the finite discrete space Fin N with weight function w, given
by the sum of w over outcomes satisfying E. -/
noncomputable def finProb : ∀ (N : ℕ), (Fin N → ℝ) → (Fin N → Prop) → ℝ :=
  fun (N : ℕ) (w : Fin N → ℝ) (E : Fin N → Prop) => Finset.sum (Finset.univ : Finset (Fin N))
    (Set.indicator (Set.ofPred E) w)

/-- By convexity of the exponential function, for every B > 0, real t, and x in [0, B], exp(t * x) ≤
1 + ((exp(t * B) - 1) / B) * x. -/
theorem exp_mul_le_linear_on_Icc :
    ∀ (B : ℝ), (0 : ℝ) < B → ∀ (t : ℝ), ∀ (x : ℝ), (0 : ℝ) ≤ x → x ≤ B →
      Real.exp (t * x) ≤ (1 : ℝ) + ((Real.exp (t * B) - (1 : ℝ)) / B) * x := by
  intro B hB t x hx0 hxB
  have hy0 : (0 : ℝ) ≤ x / B := div_nonneg hx0 (le_of_lt hB)
  have hy1 : x / B ≤ (1 : ℝ) := (div_le_one hB).mpr hxB
  have h1y : (0 : ℝ) ≤ (1 : ℝ) - x / B := sub_nonneg.mpr hy1
  have hsum : ((1 : ℝ) - x / B) + (x / B) = (1 : ℝ) := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * B)) h1y hy0 hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : (x / B) * (t * B) = t * x := by
    field_simp [ne_of_gt hB]
  rw [harg] at hconv
  have hrhs : (1 : ℝ) - x / B + x / B * Real.exp (t * B) =
      (1 : ℝ) + ((Real.exp (t * B) - (1 : ℝ)) / B) * x := by
    field_simp [ne_of_gt hB]
    ring
  linarith

/-- If random variables X_0, ..., X_{m-1} on (Fin N, w) are mutually independent with total weight
1, then for any real functions f_0, ..., f_{m-1}, the expectation of the product ∏_i f_i(X_i) equals
the product of the expectations ∏_i E[f_i(X_i)]. -/
theorem finExp_prod_of_indep :
    ∀ (N : ℕ), ∀ (m : ℕ), ∀ (w : Fin N → ℝ), Finset.sum (Finset.univ : Finset (Fin N)) w = (1 : ℝ) →
      ∀ (X : Fin m → Fin N → ℝ), (∀ (r : Fin m → ℝ), finProb N w (fun (ω : Fin N) => ∀ (i : Fin m),
      X i ω = r i) = Finset.prod (Finset.univ : Finset (Fin m)) (fun (i : Fin m) =>
      finProb N w (fun (ω : Fin N) => X i ω = r i))) → ∀ (f : Fin m → ℝ →
      ℝ), finExp N w (fun (ω : Fin N) => Finset.prod (Finset.univ : Finset (Fin m)) (fun (i : Fin m) =>
      f i (X i ω))) = Finset.prod (Finset.univ : Finset (Fin m)) (fun (i : Fin m) =>
      finExp N w (fun (ω : Fin N) => f i (X i ω))) := by
  intro N m w hwsum X hindep f
  classical
  -- Image finset of each coordinate X_i, and product finset of value tuples.
  let R : Fin m → Finset ℝ := fun i => Finset.image (X i) (Finset.univ : Finset (Fin N))
  let Rall : Finset (Fin m → ℝ) := Fintype.piFinset R
  let Φ : Fin N → (Fin m → ℝ) := fun ω i => X i ω
  have hmaps : ∀ ω ∈ (Finset.univ : Finset (Fin N)), Φ ω ∈ Rall := by
    intro ω hω
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem (X i) (Finset.mem_univ ω)
  -- Partition the joint expectation by fibers of Φ.
  have hlhs :
      finExp N w (fun ω => Finset.prod Finset.univ (fun i => f i (X i ω))) =
      Finset.sum Rall (fun r =>
        (Finset.prod Finset.univ (fun i => f i (r i))) *
        finProb N w (fun ω => ∀ i, X i ω = r i)) := by
    unfold finExp finProb
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro r hr
    have hfilt :
        Finset.sum (Finset.filter (fun ω => Φ ω = r) Finset.univ)
          (fun ω => w ω * Finset.prod Finset.univ (fun i => f i (X i ω))) =
        Finset.sum (Finset.filter (fun ω => Φ ω = r) Finset.univ)
          (fun ω => (Finset.prod Finset.univ (fun i => f i (r i))) * w ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      have hEq : Φ ω = r := (Finset.mem_filter.mp hω).2
      have hcoord : ∀ i, X i ω = r i := fun i => congrFun hEq i
      have hprod :
          Finset.prod Finset.univ (fun i => f i (X i ω)) =
          Finset.prod Finset.univ (fun i => f i (r i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hcoord i]
      rw [hprod, mul_comm]
    rw [hfilt, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω hω
    by_cases h : ∀ i, X i ω = r i
    · have hΦ : Φ ω = r := funext h
      rw [ite_eq_left hΦ, Set.indicator_of_mem h]
    · have hΦ : Φ ω ≠ r := fun heq => h (fun i => congrFun heq i)
      rw [ite_eq_right hΦ, Set.indicator_of_notMem h]
  -- Partition each marginal expectation E[f_i(X_i)] by fibers of X_i.
  have hcoord_exp :
      ∀ i : Fin m,
        finExp N w (fun ω => f i (X i ω)) =
        Finset.sum (R i) (fun x => f i x * finProb N w (fun ω => X i ω = x)) := by
    intro i
    have hmaps_i : ∀ ω ∈ (Finset.univ : Finset (Fin N)), X i ω ∈ R i :=
      fun ω hω => Finset.mem_image_of_mem (X i) (Finset.mem_univ ω)
    unfold finExp finProb
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_i]
    apply Finset.sum_congr rfl
    intro x hx
    have hfilt :
        Finset.sum (Finset.filter (fun ω => X i ω = x) Finset.univ) (fun ω => w ω * f i (X i ω)) =
        Finset.sum (Finset.filter (fun ω => X i ω = x) Finset.univ) (fun ω => f i x * w ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [(Finset.mem_filter.mp hω).2, mul_comm]
    rw [hfilt, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω hω
    by_cases h : X i ω = x
    · rw [ite_eq_left h, Set.indicator_of_mem h]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  -- Substitute mutual independence and apply the product-of-sums distributive identity.
  rw [hlhs]
  have hsubst :
      Finset.sum Rall (fun r =>
        (Finset.prod Finset.univ (fun i => f i (r i))) *
        finProb N w (fun ω => ∀ i, X i ω = r i)) =
      Finset.sum Rall (fun r =>
        Finset.prod Finset.univ (fun i => f i (r i) * finProb N w (fun ω => X i ω = r i))) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hindep r, ← Finset.prod_mul_distrib]
  rw [hsubst]
  have hdist :
      Finset.prod (Finset.univ : Finset (Fin m))
        (fun i => Finset.sum (R i) (fun x => f i x * finProb N w (fun ω => X i ω = x))) =
      Finset.sum Rall (fun r =>
        Finset.prod Finset.univ (fun i => f i (r i) * finProb N w (fun ω => X i ω = r i))) :=
    Finset.prod_univ_sum R (fun i x => f i x * finProb N w (fun ω => X i ω = x))
  rw [← hdist]
  apply Finset.prod_congr rfl
  intro i hi
  exact (hcoord_exp i).symm

/-- Markov's inequality on Fin N: for nonnegative weights w, a nonnegative random variable Y, and
any threshold a > 0, the probability that Y ≥ a is at most E[Y] / a. -/
theorem finProb_markov :
    ∀ (N : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) → ∀ (Y : Fin N →
      ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ Y ω) → ∀ (a : ℝ), (0 : ℝ) < a →
      finProb N w (fun (ω : Fin N) => a ≤ Y ω) ≤ finExp N w Y / a := by
  intro N w hw Y hY a ha
  rw [le_div_iff₀ ha]
  unfold finProb finExp
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω hω
  classical
  by_cases h : a ≤ Y ω
  · rw [Set.indicator_of_mem h]
    exact mul_le_mul_of_nonneg_left h (hw ω)
  · rw [Set.indicator_of_notMem h, zero_mul]
    exact mul_nonneg (hw ω) (hY ω)

/-- For a nonnegative weight function on Fin N, if event E implies event F pointwise, then the
probability of E is at most the probability of F. -/
theorem finProb_mono :
    ∀ (N : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) → ∀ (E : Fin N → Prop), ∀ (F : Fin N →
      Prop), (∀ (ω : Fin N), E ω → F ω) → finProb N w E ≤ finProb N w F := by
  intro N w hw E F hEF
  unfold finProb
  apply Finset.sum_le_sum
  intro ω hω
  classical
  by_cases hE : E ω
  · have hF : F ω := hEF ω hE
    rw [Set.indicator_of_mem hE, Set.indicator_of_mem hF]
  · rw [Set.indicator_of_notMem hE]
    by_cases hF : F ω
    · rw [Set.indicator_of_mem hF]
      exact hw ω
    · rw [Set.indicator_of_notMem hF]

/-- For a nonnegative weight function on Fin N, the probability of a disjunction E ∨ F is at most
the sum of the probabilities of E and F. -/
theorem finProb_union_le :
    ∀ (N : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) → ∀ (E : Fin N → Prop), ∀ (F : Fin N →
      Prop), finProb N w (fun (ω : Fin N) => E ω ∨ F ω) ≤ finProb N w E + finProb N w F := by
  intro N w hw E F
  unfold finProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω hω
  classical
  by_cases hE : E ω
  · have hEF : E ω ∨ F ω := Or.inl hE
    rw [Set.indicator_of_mem hEF, Set.indicator_of_mem hE]
    have hF_nonneg : (0 : ℝ) ≤ Set.indicator (Set.ofPred F) w ω := by
      by_cases hF : F ω
      · rw [Set.indicator_of_mem hF]; exact hw ω
      · rw [Set.indicator_of_notMem hF]
    linarith
  · by_cases hF : F ω
    · have hEF : E ω ∨ F ω := Or.inr hF
      rw [Set.indicator_of_mem hEF, Set.indicator_of_notMem hE, Set.indicator_of_mem hF, zero_add]
    · have hnotEF : ¬(E ω ∨ F ω) := fun h => h.elim hE hF
      rw [Set.indicator_of_notMem hnotEF, Set.indicator_of_notMem hE, Set.indicator_of_notMem hF, add_zero]

/-- For a random variable Y taking values in [0, B] (B > 0) on a finite probability space (Fin N,
w), its moment generating function satisfies E[exp(t * Y)] ≤ exp(((exp(t * B) - 1) / B) * E[Y]) for
every real t. -/
theorem finExp_exp_mul_le_of_Icc :
    ∀ (N : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) →
      Finset.sum (Finset.univ : Finset (Fin N)) w = (1 : ℝ) → ∀ (B : ℝ), (0 : ℝ) < B → ∀ (Y : Fin N →
      ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ Y ω ∧ Y ω ≤ B) → ∀ (t : ℝ), finExp N w (fun (ω : Fin N) =>
      Real.exp (t * Y ω)) ≤ Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w Y) := by
  intro N w hw hwsum B hB Y hY t
  have hlin :
      finExp N w (fun ω => Real.exp (t * Y ω)) ≤
      (1 : ℝ) + ((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w Y := by
    unfold finExp
    calc
      Finset.sum Finset.univ (fun ω => w ω * Real.exp (t * Y ω))
          ≤ Finset.sum Finset.univ (fun ω =>
              w ω * ((1 : ℝ) + ((Real.exp (t * B) - (1 : ℝ)) / B) * Y ω)) := by
            apply Finset.sum_le_sum
            intro ω hω
            exact mul_le_mul_of_nonneg_left
              (exp_mul_le_linear_on_Icc B hB t (Y ω) (hY ω).1 (hY ω).2) (hw ω)
      _ = Finset.sum Finset.univ (fun ω => w ω) +
          ((Real.exp (t * B) - (1 : ℝ)) / B) * Finset.sum Finset.univ (fun ω => w ω * Y ω) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro ω hω
            ring
      _ = (1 : ℝ) + ((Real.exp (t * B) - (1 : ℝ)) / B) * Finset.sum Finset.univ (fun ω => w ω * Y ω) := by
            rw [hwsum]
  have hexp :
      (1 : ℝ) + ((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w Y ≤
      Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w Y) := by
    have h := Real.add_one_le_exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w Y)
    linarith
  exact le_trans hlin hexp

/-- Finite union bound on Fin N: for nonnegative weights w and L events E_0, ..., E_{L-1}, the
probability that at least one E_ℓ occurs is at most the sum of their individual probabilities. -/
theorem finProb_exists_fin_le :
    ∀ (N : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) → ∀ (L : ℕ), ∀ (E : Fin L → Fin N →
      Prop), finProb N w (fun (ω : Fin N) => ∃ (ℓ : Fin L), E ℓ ω) ≤
      Finset.sum (Finset.univ : Finset (Fin L)) (fun (ℓ : Fin L) => finProb N w (E ℓ)) := by
  intro N w hw L
  induction L with
  | zero =>
    intro E
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    unfold finProb
    have hzero : ∀ (ω : Fin N), Set.indicator (Set.ofPred (fun (ω : Fin N) => ∃ (ℓ : Fin 0), E ℓ ω)) w ω = 0 := by
      intro ω
      have hnot : ¬(∃ (ℓ : Fin 0), E ℓ ω) := by
        rintro ⟨ℓ, hℓ⟩
        exact Fin.elim0 ℓ
      exact Set.indicator_of_notMem hnot w
    simp_rw [hzero]
    simp
  | succ L ih =>
    intro E
    have hmono : finProb N w (fun ω => ∃ (ℓ : Fin (L + 1)), E ℓ ω) ≤
        finProb N w (fun ω => E 0 ω ∨ ∃ (ℓ : Fin L), E (Fin.succ ℓ) ω) := by
      apply finProb_mono N w hw
      intro ω hω
      obtain ⟨ℓ, hℓ⟩ := hω
      revert hℓ
      apply Fin.cases (motive := fun ℓ => E ℓ ω → E 0 ω ∨ ∃ (j : Fin L), E (Fin.succ j) ω)
      · intro h0; exact Or.inl h0
      · intro j hj; exact Or.inr ⟨j, hj⟩
    have hunion := finProb_union_le N w hw (E 0) (fun ω => ∃ (ℓ : Fin L), E (Fin.succ ℓ) ω)
    have hih := ih (fun ℓ => E (Fin.succ ℓ))
    rw [Fin.sum_univ_succ]
    linarith

/-- For mutually independent random variables X_0, ..., X_{m-1} taking values in [0, B] (B > 0) on
(Fin N, w), the moment generating function of their sum satisfies E[exp(t * ∑ X_i)] ≤ exp(((exp(t *
B) - 1) / B) * ∑ E[X_i]) for every real t. -/
theorem finExp_exp_sum_le_of_indep_Icc :
    ∀ (N : ℕ), ∀ (m : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) →
      Finset.sum (Finset.univ : Finset (Fin N)) w = (1 : ℝ) → ∀ (X : Fin m → Fin N → ℝ), (∀ (r : Fin m →
      ℝ), finProb N w (fun (ω : Fin N) => ∀ (i : Fin m), X i ω = r i) =
      Finset.prod (Finset.univ : Finset (Fin m)) (fun (i : Fin m) => finProb N w (fun (ω : Fin N) =>
      X i ω = r i))) → ∀ (B : ℝ), (0 : ℝ) < B → (∀ (i : Fin m), ∀ (ω : Fin N), (0 : ℝ) ≤ X i ω ∧
      X i ω ≤ B) → ∀ (t : ℝ), finExp N w (fun (ω : Fin N) =>
      Real.exp (t * Finset.sum (Finset.univ : Finset (Fin m)) (fun (i : Fin m) => X i ω))) ≤
      Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * Finset.sum (Finset.univ : Finset (Fin m)) (fun
      (i : Fin m) => finExp N w (X i))) := by
  intro N m w hw hwsum X hindep B hB hX t
  have hrewrite :
      finExp N w (fun ω => Real.exp (t * Finset.sum Finset.univ (fun i => X i ω))) =
      finExp N w (fun ω => Finset.prod Finset.univ (fun i => Real.exp (t * X i ω))) := by
    unfold finExp
    apply Finset.sum_congr rfl
    intro ω hω
    change w ω * Real.exp (t * Finset.sum Finset.univ (fun i => X i ω)) =
      w ω * Finset.prod Finset.univ (fun i => Real.exp (t * X i ω))
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hrewrite]
  rw [finExp_prod_of_indep N m w hwsum X hindep (fun i x => Real.exp (t * x))]
  have hprod :
      Finset.prod (Finset.univ : Finset (Fin m)) (fun i => finExp N w (fun ω => Real.exp (t * X i ω))) ≤
      Finset.prod (Finset.univ : Finset (Fin m)) (fun i => Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w (X i))) := by
    have hnonneg : ∀ (i : Fin m), (0 : ℝ) ≤ finExp N w (fun ω => Real.exp (t * X i ω)) := by
      intro i
      unfold finExp
      exact Finset.sum_nonneg (fun ω hω => mul_nonneg (hw ω) (le_of_lt (Real.exp_pos (t * X i ω))))
    have hle : ∀ (i : Fin m),
        finExp N w (fun ω => Real.exp (t * X i ω)) ≤
        Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w (X i)) :=
      fun i => finExp_exp_mul_le_of_Icc N w hw hwsum B hB (X i) (hX i) t
    have hind : ∀ (s : Finset (Fin m)),
        Finset.prod s (fun i => finExp N w (fun ω => Real.exp (t * X i ω))) ≤
        Finset.prod s (fun i => Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w (X i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a) ih (Finset.prod_nonneg (fun i hi => hnonneg i))
          (le_of_lt (Real.exp_pos (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w (X a))))
    exact hind Finset.univ
  calc
    Finset.prod (Finset.univ : Finset (Fin m)) (fun i => finExp N w (fun ω => Real.exp (t * X i ω)))
        ≤ Finset.prod (Finset.univ : Finset (Fin m))
            (fun i => Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w (X i))) := hprod
    _ = Real.exp (Finset.sum (Finset.univ : Finset (Fin m))
            (fun i => ((Real.exp (t * B) - (1 : ℝ)) / B) * finExp N w (X i))) := by
          rw [← Real.exp_sum]
    _ = Real.exp (((Real.exp (t * B) - (1 : ℝ)) / B) *
            Finset.sum (Finset.univ : Finset (Fin m)) (fun i => finExp N w (X i))) := by
          rw [← Finset.mul_sum]

/-- Bounded-summand multiplicative Chernoff bound: for mutually independent random variables X_0,
..., X_{m-1} in [0, B] (B > 0) with sum of expectations at most μ > 0 and z > μ, the probability
that ∑ X_i ≥ z is at most (exp(1) * μ / z)^(z / B). -/
theorem chernoff_bounded_upper_tail :
    ∀ (N : ℕ), ∀ (m : ℕ), ∀ (w : Fin N → ℝ), (∀ (ω : Fin N), (0 : ℝ) ≤ w ω) →
      Finset.sum (Finset.univ : Finset (Fin N)) w = (1 : ℝ) → ∀ (X : Fin m → Fin N → ℝ), (∀ (r : Fin m →
      ℝ), Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun (ω : Fin N) =>
      ∀ (i : Fin m), X i ω = r i)) w) = Finset.prod (Finset.univ : Finset (Fin m)) (fun (i : Fin m) =>
      Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun (ω : Fin N) => X i ω =
      r i)) w))) → ∀ (B : ℝ), (0 : ℝ) < B → (∀ (i : Fin m), ∀ (ω : Fin N), (0 : ℝ) ≤ X i ω ∧
      X i ω ≤ B) → ∀ (μ : ℝ), (0 : ℝ) < μ → Finset.sum (Finset.univ : Finset (Fin m)) (fun
      (i : Fin m) => Finset.sum (Finset.univ : Finset (Fin N)) (fun (ω : Fin N) => w ω * X i ω)) ≤ μ →
      ∀ (z : ℝ), μ < z → Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun
      (ω : Fin N) => z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun (i : Fin m) => X i ω))) w) ≤
      Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B) := by
  intro N m w hw hwsum X hindep B hB hX μ hμ hsumμ z hμz
  have hz : (0 : ℝ) < z := lt_trans hμ hμz
  have hratio : (1 : ℝ) < z / μ := (one_lt_div hμ).mpr hμz
  have hlog : (0 : ℝ) < Real.log (z / μ) := Real.log_pos hratio
  set t : ℝ := Real.log (z / μ) / B
  have ht : (0 : ℝ) < t := div_pos hlog hB
  -- Bound the tail probability by Markov's inequality on exp(t * ∑ X_i).
  have hmono :
      finProb N w (fun ω => z ≤ Finset.sum Finset.univ (fun i => X i ω)) ≤
      finProb N w (fun ω => Real.exp (t * z) ≤ Real.exp (t * Finset.sum Finset.univ (fun i => X i ω))) := by
    apply finProb_mono N w hw
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt ht))
  have hmarkov :
      finProb N w (fun ω => Real.exp (t * z) ≤ Real.exp (t * Finset.sum Finset.univ (fun i => X i ω))) ≤
      finExp N w (fun ω => Real.exp (t * Finset.sum Finset.univ (fun i => X i ω))) / Real.exp (t * z) :=
    finProb_markov N w hw (fun ω => Real.exp (t * Finset.sum Finset.univ (fun i => X i ω)))
      (fun ω => le_of_lt (Real.exp_pos (t * Finset.sum Finset.univ (fun i => X i ω))))
      (Real.exp (t * z)) (Real.exp_pos (t * z))
  -- Apply the MGF bound at t = log(z / μ) / B.
  have htB : t * B = Real.log (z / μ) := by
    dsimp [t]
    field_simp [ne_of_gt hB]
  have hexptB : Real.exp (t * B) = z / μ := by
    rw [htB, Real.exp_log (div_pos hz hμ)]
  have hcoeff_pos : (0 : ℝ) ≤ (Real.exp (t * B) - (1 : ℝ)) / B := by
    rw [hexptB]
    exact div_nonneg (sub_nonneg.mpr (le_of_lt hratio)) (le_of_lt hB)
  have hmgf :
      finExp N w (fun ω => Real.exp (t * Finset.sum Finset.univ (fun i => X i ω))) ≤
      Real.exp ((z - μ) / B) := by
    have h1 := finExp_exp_sum_le_of_indep_Icc N m w hw hwsum X hindep B hB hX t
    have h2 :
        ((Real.exp (t * B) - (1 : ℝ)) / B) *
          Finset.sum (Finset.univ : Finset (Fin m)) (fun i => finExp N w (X i)) ≤
        ((Real.exp (t * B) - (1 : ℝ)) / B) * μ :=
      mul_le_mul_of_nonneg_left hsumμ hcoeff_pos
    have h3 : ((Real.exp (t * B) - (1 : ℝ)) / B) * μ = (z - μ) / B := by
      rw [hexptB]
      field_simp [ne_of_gt hμ, ne_of_gt hB]
    exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
  -- Combine and rewrite in rpow form.
  have hcomb :
      finProb N w (fun ω => z ≤ Finset.sum Finset.univ (fun i => X i ω)) ≤
      Real.exp ((z - μ) / B - t * z) := by
    calc
      finProb N w (fun ω => z ≤ Finset.sum Finset.univ (fun i => X i ω))
          ≤ finExp N w (fun ω => Real.exp (t * Finset.sum Finset.univ (fun i => X i ω))) / Real.exp (t * z) :=
            le_trans hmono hmarkov
      _ ≤ Real.exp ((z - μ) / B) / Real.exp (t * z) :=
            div_le_div_of_nonneg_right hmgf (le_of_lt (Real.exp_pos (t * z)))
      _ = Real.exp ((z - μ) / B - t * z) := by rw [← Real.exp_sub]
  have hbase_pos : (0 : ℝ) < (Real.exp (1 : ℝ) * μ) / z :=
    div_pos (mul_pos (Real.exp_pos 1) hμ) hz
  have hlog_eq : Real.log ((Real.exp (1 : ℝ) * μ) / z) = (1 : ℝ) - Real.log (z / μ) := by
    rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos 1) hμ)) (ne_of_gt hz),
        Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hμ),
        Real.log_exp,
        Real.log_div (ne_of_gt hz) (ne_of_gt hμ)]
    ring
  have hexp_le :
      (z - μ) / B - t * z ≤ Real.log ((Real.exp (1 : ℝ) * μ) / z) * (z / B) := by
    rw [hlog_eq]
    dsimp [t]
    have hneg : -(μ / B) ≤ (0 : ℝ) := neg_nonpos.mpr (div_nonneg (le_of_lt hμ) (le_of_lt hB))
    have halg :
        (z - μ) / B - Real.log (z / μ) / B * z =
        ((1 : ℝ) - Real.log (z / μ)) * (z / B) - μ / B := by
      field_simp [ne_of_gt hB]
      ring
    linarith
  have hrpow :
      Real.exp (Real.log ((Real.exp (1 : ℝ) * μ) / z) * (z / B)) =
      Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B) := by
    symm
    exact Real.rpow_def_of_pos hbase_pos (z / B)
  exact le_trans hcomb (by rw [← hrpow]; exact Real.exp_le_exp.mpr hexp_le)

/-- On the uniform product space (Fin m → Fin Q) with Q ≥ 1, if L functions g_ℓ(i, t) ∈ [0, B] each
have mean sum at most μ < z and L * (e μ / z)^(z / B) < 1, then some tuple ω : Fin m → Fin Q
satisfies ∑_i g_ℓ(i, ω_i) < z for all ℓ. -/
theorem uniform_product_exists_small_sum :
    ∀ (m : ℕ), ∀ (Q : ℕ), (1 : ℕ) ≤ Q → ∀ (L : ℕ), ∀ (B : ℝ), (0 : ℝ) < B → ∀ (μ : ℝ), (0 : ℝ) < μ →
      ∀ (z : ℝ), μ < z → ∀ (g : Fin L → Fin m → Fin Q → ℝ), (∀ (ℓ : Fin L), ∀ (i : Fin m),
      ∀ (t : Fin Q), (0 : ℝ) ≤ g ℓ i t ∧ g ℓ i t ≤ B) → (∀ (ℓ : Fin L),
      Finset.sum (Finset.univ : Finset (Fin m)) (fun (i : Fin m) =>
      ((1 : ℝ) / (Q : ℝ)) * Finset.sum (Finset.univ : Finset (Fin Q)) (fun (t : Fin Q) => g ℓ i t)) ≤
      μ) → (L : ℝ) * Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B) < (1 : ℝ) → ∃ (ω : Fin m → Fin Q),
      ∀ (ℓ : Fin L), Finset.sum (Finset.univ : Finset (Fin m)) (fun (i : Fin m) => g ℓ i (ω i)) < z :=
      by
  intro m Q hQ L B hB μ hμ z hμz g hg hgmean hthresh
  classical
  let Ω := Fin m → Fin Q
  let N : ℕ := Fintype.card Ω
  have hcardΩ : N = Q ^ m := by
    simp [N, Ω]
  have hNpos_nat : 0 < N := by
    rw [hcardΩ]
    exact pow_pos (by omega) m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : Fin N ≃ Ω := (Fintype.equivFin Ω).symm
  let wu : Fin N → ℝ := fun η => (1 : ℝ) / (N : ℝ)
  have hwu_nn : ∀ η : Fin N, (0 : ℝ) ≤ wu η := fun η => div_nonneg zero_le_one (le_of_lt hNpos)
  have hwu_sum : Finset.sum (Finset.univ : Finset (Fin N)) wu = (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hNpos]
  -- Exact cylinder probability formula under the uniform distribution on Fin m → Fin Q.
  have hpi_prob : ∀ (A : Fin m → Finset (Fin Q)),
      Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun η => ∀ (i : Fin m), e η i ∈ A i)) wu) =
      Finset.prod (Finset.univ : Finset (Fin m)) (fun i => ((A i).card : ℝ) / (Q : ℝ)) := by
    intro A
    have hcomp : Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun η => ∀ (i : Fin m), e η i ∈ A i)) wu) =
        Finset.sum (Finset.univ : Finset Ω) (Set.indicator (Set.ofPred (fun ω' => ∀ (i : Fin m), ω' i ∈ A i)) (fun ω' => (1 : ℝ) / (N : ℝ))) := by
      have h1 := Equiv.sum_comp e (fun ω => Set.indicator (Set.ofPred (fun ω' => ∀ (i : Fin m), ω' i ∈ A i)) (fun ω' => (1 : ℝ) / (N : ℝ)) ω)
      rw [← h1]
      apply Finset.sum_congr rfl
      intro η hη
      by_cases h : ∀ (i : Fin m), e η i ∈ A i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hcomp]
    have hsub : Finset.sum (Finset.univ : Finset Ω) (Set.indicator (Set.ofPred (fun ω' => ∀ (i : Fin m), ω' i ∈ A i)) (fun ω' => (1 : ℝ) / (N : ℝ))) =
        ((Fintype.piFinset A).card : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset A))]
      · rw [Finset.sum_congr rfl (fun ω hω => Set.indicator_of_mem (Fintype.mem_piFinset.mp hω) (fun ω' => (1 : ℝ) / (N : ℝ))), Finset.sum_const, nsmul_eq_mul]
      · intro ω hω hnot
        exact Set.indicator_of_notMem (mt Fintype.mem_piFinset.mpr hnot) (fun ω' => (1 : ℝ) / (N : ℝ))
    rw [hsub, Fintype.card_piFinset, hcardΩ]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  -- Apply chernoff_bounded_upper_tail to each test index ℓ.
  have htail : ∀ (ℓ : Fin L),
      finProb N wu (fun η => z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i))) ≤
      Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B) := by
    intro ℓ
    let X : Fin m → Fin N → ℝ := fun i η => g ℓ i (e η i)
    have hindep : ∀ (r : Fin m → ℝ),
        Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun η => ∀ (i : Fin m), X i η = r i)) wu) =
        Finset.prod (Finset.univ : Finset (Fin m)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun η => X i η = r i)) wu)) := by
      intro r
      let A : Fin m → Finset (Fin Q) := fun i => Finset.univ.filter (fun t => g ℓ i t = r i)
      have hlhs : Finset.sum (Finset.univ : Finset (Fin N)) (Set.indicator (Set.ofPred (fun η => ∀ (i : Fin m), X i η = r i)) wu) =
          Finset.prod (Finset.univ : Finset (Fin m)) (fun i => ((A i).card : ℝ) / (Q : ℝ)) := by
        have hcongr : Set.ofPred (fun η => ∀ (i : Fin m), X i η = r i) = Set.ofPred (fun η => ∀ (i : Fin m), e η i ∈ A i) := by
          ext η; simp [A, X]
        rw [hcongr]
        exact hpi_prob A
      rw [hlhs]
      apply Finset.prod_congr rfl
      intro i₀ hi₀
      let Bi : Fin m → Finset (Fin Q) := fun j => if j = i₀ then A i₀ else Finset.univ
      have hcongr : Set.ofPred (fun η => X i₀ η = r i₀) = Set.ofPred (fun η => ∀ (j : Fin m), e η j ∈ Bi j) := by
        ext η
        simp only [Set.mem_ofPred_eq, Bi]
        constructor
        · intro h j
          by_cases hj : j = i₀
          · rw [ite_eq_left hj, hj]
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            exact h
          · rw [ite_eq_right hj]
            exact Finset.mem_univ (e η j)
        · intro h
          have hi := h i₀
          rw [ite_eq_left rfl] at hi
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
      rw [hcongr, hpi_prob Bi]
      have hsingle_prod : Finset.prod (Finset.univ : Finset (Fin m)) (fun j => ((Bi j).card : ℝ) / (Q : ℝ)) =
          ((A i₀).card : ℝ) / (Q : ℝ) := by
        rw [Finset.prod_eq_single i₀]
        · dsimp only [Bi]
          rw [ite_eq_left rfl]
        · intro j hj hne
          dsimp only [Bi]
          rw [ite_eq_right hne, Finset.card_univ, Fintype.card_fin]
          exact div_self (ne_of_gt hQpos)
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      exact hsingle_prod.symm
    have hexp_coord : ∀ (i₀ : Fin m),
        Finset.sum (Finset.univ : Finset (Fin N)) (fun η => wu η * X i₀ η) =
        ((1 : ℝ) / (Q : ℝ)) * Finset.sum (Finset.univ : Finset (Fin Q)) (fun t => g ℓ i₀ t) := by
      intro i₀
      have hcomp : Finset.sum (Finset.univ : Finset (Fin N)) (fun η => wu η * X i₀ η) =
          Finset.sum (Finset.univ : Finset Ω) (fun ω => ((1 : ℝ) / (N : ℝ)) * g ℓ i₀ (ω i₀)) :=
        Equiv.sum_comp e (fun ω => ((1 : ℝ) / (N : ℝ)) * g ℓ i₀ (ω i₀))
      rw [hcomp]
      have hfib : Finset.sum (Finset.univ : Finset Ω) (fun ω => ((1 : ℝ) / (N : ℝ)) * g ℓ i₀ (ω i₀)) =
          Finset.sum (Finset.univ : Finset (Fin Q)) (fun t =>
            Finset.sum (Finset.univ.filter (fun (ω : Ω) => ω i₀ = t)) (fun ω => ((1 : ℝ) / (N : ℝ)) * g ℓ i₀ t)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun (ω : Ω) => ω i₀) (fun ω hω => Finset.mem_univ (ω i₀))]
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro ω hω
        simp only [Finset.mem_filter] at hω
        rw [hω.2]
      rw [hfib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_const, nsmul_eq_mul]
      let Bt : Fin m → Finset (Fin Q) := fun j => if j = i₀ then {t} else Finset.univ
      have hfilt_eq : Finset.univ.filter (fun (ω : Ω) => ω i₀ = t) = Fintype.piFinset Bt := by
        ext ω
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, Bt]
        constructor
        · intro h j
          by_cases hj : j = i₀
          · rw [ite_eq_left hj, hj, Finset.mem_singleton]; exact h
          · rw [ite_eq_right hj]; exact Finset.mem_univ (ω j)
        · intro h
          have hi := h i₀
          rw [ite_eq_left rfl, Finset.mem_singleton] at hi
          exact hi
      have hratio : ((Finset.univ.filter (fun (ω : Ω) => ω i₀ = t)).card : ℝ) * ((1 : ℝ) / (N : ℝ)) = (1 : ℝ) / (Q : ℝ) := by
        rw [hfilt_eq, Fintype.card_piFinset, hcardΩ]
        push_cast
        have h1 : (Finset.prod (Finset.univ : Finset (Fin m)) (fun j => ((Bt j).card : ℝ))) / ((Q : ℝ) ^ m) =
            Finset.prod (Finset.univ : Finset (Fin m)) (fun j => ((Bt j).card : ℝ) / (Q : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h2 : Finset.prod (Finset.univ : Finset (Fin m)) (fun j => ((Bt j).card : ℝ) / (Q : ℝ)) = (1 : ℝ) / (Q : ℝ) := by
          rw [Finset.prod_eq_single i₀]
          · dsimp only [Bt]; rw [ite_eq_left rfl, Finset.card_singleton, Nat.cast_one]
          · intro j hj hne
            dsimp only [Bt]; rw [ite_eq_right hne, Finset.card_univ, Fintype.card_fin]
            exact div_self (ne_of_gt hQpos)
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        have h3 : (Finset.prod (Finset.univ : Finset (Fin m)) (fun j => ((Bt j).card : ℝ))) * ((1 : ℝ) / ((Q : ℝ) ^ m)) =
            (Finset.prod (Finset.univ : Finset (Fin m)) (fun j => ((Bt j).card : ℝ))) / ((Q : ℝ) ^ m) := by ring
        rw [h3, h1, h2]
      calc ((Finset.univ.filter (fun (ω : Ω) => ω i₀ = t)).card : ℝ) * (((1 : ℝ) / (N : ℝ)) * g ℓ i₀ t)
          = (((Finset.univ.filter (fun (ω : Ω) => ω i₀ = t)).card : ℝ) * ((1 : ℝ) / (N : ℝ))) * g ℓ i₀ t := by ring
        _ = ((1 : ℝ) / (Q : ℝ)) * g ℓ i₀ t := by rw [hratio]
    have hmean_le : Finset.sum (Finset.univ : Finset (Fin m)) (fun i => Finset.sum (Finset.univ : Finset (Fin N)) (fun η => wu η * X i η)) ≤ μ := by
      simp_rw [hexp_coord]
      exact hgmean ℓ
    exact chernoff_bounded_upper_tail N m wu hwu_nn hwu_sum X hindep B hB (fun i η => hg ℓ i (e η i)) μ hμ hmean_le z hμz
  -- Apply the finite union bound over all ℓ : Fin L to find a good tuple ω.
  have hbad : finProb N wu (fun η => ∃ (ℓ : Fin L), z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i))) < (1 : ℝ) := by
    have hu := finProb_exists_fin_le N wu hwu_nn L (fun ℓ η => z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i)))
    have hsum_le : Finset.sum (Finset.univ : Finset (Fin L)) (fun ℓ => finProb N wu (fun η => z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i)))) ≤
        (L : ℝ) * Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B) := by
      calc Finset.sum (Finset.univ : Finset (Fin L)) (fun ℓ => finProb N wu (fun η => z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i))))
          ≤ Finset.sum (Finset.univ : Finset (Fin L)) (fun ℓ => Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B)) :=
            Finset.sum_le_sum (fun ℓ hℓ => htail ℓ)
        _ = (L : ℝ) * Real.rpow ((Real.exp (1 : ℝ) * μ) / z) (z / B) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hex : ∃ (η₀ : Fin N), ¬(∃ (ℓ : Fin L), z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η₀ i))) := by
    by_contra hall
    push Not at hall
    have hprob1 : finProb N wu (fun η => ∃ (ℓ : Fin L), z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i))) = (1 : ℝ) := by
      unfold finProb
      have hcongr : ∀ η : Fin N, Set.indicator (Set.ofPred (fun η => ∃ (ℓ : Fin L), z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i)))) wu η = wu η := by
        intro η
        have hη : η ∈ Set.ofPred (fun η => ∃ (ℓ : Fin L), z ≤ Finset.sum (Finset.univ : Finset (Fin m)) (fun i => g ℓ i (e η i))) := hall η
        exact Set.indicator_of_mem hη wu
      simp_rw [hcongr]
      exact hwu_sum
    linarith
  obtain ⟨η₀, hη₀⟩ := hex
  push Not at hη₀
  exact ⟨e η₀, hη₀⟩

end Erdos66
