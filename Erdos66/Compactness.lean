module

public import Mathlib

/-! # Closed prefix conditions and a single infinite witness -/

@[expose] public section

namespace Erdos66

/-- Shows that any subset of the Cantor space ℕ → Bool whose membership depends only on the first n
+ 1 coordinates is closed in the product topology. -/
theorem isClosed_of_prefix_invariant :
    ∀ (S : Set (ℕ → Bool)), ∀ (n : ℕ), (∀ (f : ℕ → Bool), ∀ (g : ℕ → Bool), (∀ (k : ℕ), k ≤ n →
      f k = g k) → (f ∈ S ↔ g ∈ S)) → IsClosed S := by
  intro S n hinv
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  -- Form the finite basic cylinder fixing coordinates 0, ..., n to match f.
  let U : Set (ℕ → Bool) :=
    ⋂ (k : ℕ), ⋂ (hk : k ∈ (Finset.range (n + 1) : Set ℕ)),
      Set.preimage (fun (g : ℕ → Bool) => g k) (Singleton.singleton (f k))
  have hopen : IsOpen U := by
    apply Set.Finite.isOpen_biInter (Finset.finite_toSet (Finset.range (n + 1)))
    intro k hk
    exact (isOpen_discrete (Singleton.singleton (f k))).preimage (continuous_apply k)
  -- Prefix invariance forces every sequence in U to lie in Sᶜ.
  have hsub : U ⊆ Sᶜ := by
    intro g hg hgs
    have hagree : ∀ (k : ℕ), k ≤ n → f k = g k := by
      intro k hk
      have hkr : k ∈ (Finset.range (n + 1) : Set ℕ) := by
        simp [Nat.lt_succ_of_le hk]
      have hgk : g k = f k := Set.mem_iInter₂.mp hg k hkr
      exact hgk.symm
    exact hf ((hinv f g hagree).mpr hgs)
  have hmem : f ∈ U :=
    Set.mem_iInter₂.mpr (fun (k : ℕ) (hk : k ∈ (Finset.range (n + 1) : Set ℕ)) => rfl)
  exact Exists.intro U (And.intro hsub (And.intro hopen hmem))

/-- For any family of predicates P n on sets of natural numbers such that each P n depends only on
elements at most n, if every finite interval [N0, M] admits a set satisfying P n on [N0, M], then
there exists a single set satisfying P n for all n ≥ N0. -/
theorem exists_set_forall_ge_of_local_finite_approx :
    ∀ (P : ℕ → Set ℕ → Prop), ∀ (N0 : ℕ), (∀ (n : ℕ), ∀ (A : Set ℕ), ∀ (B : Set ℕ), (∀ (k : ℕ), k ≤ n →
      (k ∈ A ↔ k ∈ B)) → (P n A ↔ P n B)) → (∀ (M : ℕ), N0 ≤ M → ∃ (A : Set ℕ),
      ∀ (n : ℕ), n ∈ Set.Icc N0 M → P n A) → ∃ (A : Set ℕ), ∀ (n : ℕ), N0 ≤ n → P n A := by
  classical
  intro P N0 hLocal hApprox
  -- Encode subsets of ℕ as points of the compact Cantor space ℕ → Bool.
  let setOfBool : (ℕ → Bool) → Set ℕ := fun (f : ℕ → Bool) => {k : ℕ | f k = Bool.true}
  let F : ℕ → Set (ℕ → Bool) := fun (n : ℕ) => {f : ℕ → Bool | P n (setOfBool f)}
  let K : ℕ → Set (ℕ → Bool) :=
    fun (m : ℕ) => ⋂ (n : ℕ), ⋂ (hn : n ∈ (Finset.Icc N0 (N0 + m) : Set ℕ)), F n
  -- Locality implies each constraint set F n is closed, hence each finite intersection K m is closed and compact.
  have hF_closed : ∀ (n : ℕ), IsClosed (F n) := by
    intro n
    apply isClosed_of_prefix_invariant (F n) n
    intro f g hfg
    apply hLocal n
    intro k hk
    simp [setOfBool, hfg k hk]
  have hK_closed : ∀ (m : ℕ), IsClosed (K m) := by
    intro m
    exact isClosed_biInter (fun (n : ℕ) (hn : n ∈ (Finset.Icc N0 (N0 + m) : Set ℕ)) => hF_closed n)
  have hK_compact : ∀ (m : ℕ), IsCompact (K m) := fun (m : ℕ) => (hK_closed m).isCompact
  -- Finite-horizon witnesses show every K m is nonempty.
  have hK_nonempty : ∀ (m : ℕ), (K m).Nonempty := by
    intro m
    obtain ⟨A, hA⟩ := hApprox (N0 + m) (Nat.le_add_right N0 m)
    let fA : ℕ → Bool := fun (k : ℕ) => decide (k ∈ A)
    have hsetEq : setOfBool fA = A := by
      ext k
      simp [setOfBool, fA]
    have hmem : fA ∈ K m := by
      apply Set.mem_iInter₂.mpr
      intro n hn
      have hnIcc : n ∈ Set.Icc N0 (N0 + m) := by
        simpa [Finset.mem_coe, Finset.mem_Icc, Set.mem_Icc] using hn
      simpa [F, hsetEq] using hA n hnIcc
    exact Exists.intro fA hmem
  -- Enlarging the horizon shrinks K m, so the family K is directed under reverse inclusion.
  have hK_anti : ∀ (m1 : ℕ), ∀ (m2 : ℕ), m1 ≤ m2 → K m2 ⊆ K m1 := by
    intro m1 m2 hm f hf
    apply Set.mem_iInter₂.mpr
    intro n hn
    have hn2 : n ∈ (Finset.Icc N0 (N0 + m2) : Set ℕ) := by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢
      exact And.intro hn.1 (le_trans hn.2 (Nat.add_le_add_left hm N0))
    exact Set.mem_iInter₂.mp hf n hn2
  have hK_dir : Directed (fun (x1 : Set (ℕ → Bool)) (x2 : Set (ℕ → Bool)) => x1 ⊇ x2) K := by
    intro m1 m2
    exact Exists.intro (max m1 m2)
      (And.intro (hK_anti m1 (max m1 m2) (le_max_left m1 m2))
        (hK_anti m2 (max m1 m2) (le_max_right m1 m2)))
  -- Extract a global witness in ⋂ m, K m via Cantor's intersection theorem.
  obtain ⟨fstar, hfstar⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      K hK_dir hK_nonempty hK_compact hK_closed
  have hglobal : ∀ (n : ℕ), N0 ≤ n → P n (setOfBool fstar) := by
    intro n hn
    have hfm : fstar ∈ K (n - N0) := Set.mem_iInter.mp hfstar (n - N0)
    have hnmem : n ∈ (Finset.Icc N0 (N0 + (n - N0)) : Set ℕ) := by
      simp [hn, Nat.add_sub_of_le hn]
    exact Set.mem_iInter₂.mp hfm n hnmem
  exact Exists.intro (setOfBool fstar) hglobal

end Erdos66
