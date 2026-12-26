module

public import Erdos66.Coloring.Basic

/-! # Choosing heights for the exceptional points of each parabola -/

@[expose] public section

namespace Erdos66

/-- Maps an ordered pair (s, r) in Fin m to its canonical undirected edge (min(s, r), max(s, r)) in
(Fin m)². -/
noncomputable def patchEdge : ∀ (m : ℕ), Fin m → Fin m → Prod (Fin m) (Fin m) :=
  fun (m : ℕ) (s : Fin m) (r : Fin m) => cond (Nat.blt (Fin.val s) (Fin.val r)) (Prod.mk s r) (Prod.mk r s)

/-- The antisymmetric patch height associated to an ordered pair (s, r) in Fin m from a table z :
Fin m → Fin m → ZMod p, taking z s r when s < r and -(z r s) otherwise. -/
noncomputable def patchHeight :
    ∀ (m : ℕ), ∀ (p : ℕ), (Fin m → Fin m → ZMod p) → Fin m → Fin m → ZMod p :=
  fun (m : ℕ) (p : ℕ) (z : Fin m → Fin m → ZMod p) (s : Fin m) (r : Fin m) =>
    cond (Nat.blt (Fin.val s) (Fin.val r)) (z s r) (-(z r s))

/-- The orientation sign of an ordered pair (s, r) in Fin m, equal to 1 when s < r and -1 otherwise. -/
noncomputable def patchOri : ∀ (m : ℕ), Fin m → Fin m → ℤ :=
  fun (m : ℕ) (s : Fin m) (r : Fin m) => cond (Nat.blt (Fin.val s) (Fin.val r)) (1 : ℤ) (-(1 : ℤ))

/-- For a prime p and any nonzero linear form c on the ZMod p vector space of functions (Fin m)² →
ZMod p, p times the cardinality of the kernel of c equals the cardinality of the whole space. -/
theorem zmod_linearForm_ker_card_mul :
    ∀ (m : ℕ), ∀ (p : ℕ), Nat.Prime p → ∀ (c : Prod (Fin m) (Fin m) →
      ZMod p), (∃ (e : Prod (Fin m) (Fin m)), c e ≠ (0 : ZMod p)) →
      p * Set.ncard (Set.ofPred (fun (z : Prod (Fin m) (Fin m) →
      ZMod p) => Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) (fun (e : Prod (Fin m)
      (Fin m)) => c e * z e) = (0 : ZMod p))) = Set.ncard (Set.univ : Set (Prod (Fin m) (Fin m) →
      ZMod p)) := by
  intro m p hp c hc
  rcases hc with ⟨e₀, he₀⟩
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set L : (Prod (Fin m) (Fin m) → ZMod p) → ZMod p :=
    fun (z : Prod (Fin m) (Fin m) → ZMod p) =>
      Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) (fun (e : Prod (Fin m) (Fin m)) => c e * z e)
  set Ker : Finset (Prod (Fin m) (Fin m) → ZMod p) :=
    Finset.filter (fun (z : Prod (Fin m) (Fin m) → ZMod p) => L z = 0)
      (Finset.univ : Finset (Prod (Fin m) (Fin m) → ZMod p))
  have hncard_ker :
      Set.ncard (Set.ofPred (fun (z : Prod (Fin m) (Fin m) → ZMod p) => L z = 0)) = Ker.card := by
    have hset : Set.ofPred (fun (z : Prod (Fin m) (Fin m) → ZMod p) => L z = 0) =
        (Ker : Set (Prod (Fin m) (Fin m) → ZMod p)) := by
      ext z; simp [Ker]
    rw [hset, Set.ncard_coe_finset]
  have hncard_univ :
      Set.ncard (Set.univ : Set (Prod (Fin m) (Fin m) → ZMod p)) =
        (Finset.univ : Finset (Prod (Fin m) (Fin m) → ZMod p)).card := by
    rw [← Finset.coe_univ, Set.ncard_coe_finset]
  rw [hncard_ker, hncard_univ]
  -- Shifting coordinate e₀ by δ changes L by c e₀ * δ.
  have hL_update : ∀ (z : Prod (Fin m) (Fin m) → ZMod p) (δ : ZMod p),
      L (fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then z e₀ + δ else z e) = L z + c e₀ * δ := by
    intro z δ
    dsimp only [L]
    have hsplit : ∀ (f : Prod (Fin m) (Fin m) → ZMod p),
        Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) f =
          f e₀ + Finset.sum ((Finset.univ : Finset (Prod (Fin m) (Fin m))).erase e₀) f :=
      fun (f : Prod (Fin m) (Fin m) → ZMod p) =>
        (Finset.add_sum_erase (Finset.univ : Finset (Prod (Fin m) (Fin m))) f (Finset.mem_univ e₀)).symm
    rw [hsplit (fun (e : Prod (Fin m) (Fin m)) => c e * (if e = e₀ then z e₀ + δ else z e)),
        hsplit (fun (e : Prod (Fin m) (Fin m)) => c e * z e)]
    have hrest :
        Finset.sum ((Finset.univ : Finset (Prod (Fin m) (Fin m))).erase e₀)
          (fun (e : Prod (Fin m) (Fin m)) => c e * (if e = e₀ then z e₀ + δ else z e)) =
        Finset.sum ((Finset.univ : Finset (Prod (Fin m) (Fin m))).erase e₀)
          (fun (e : Prod (Fin m) (Fin m)) => c e * z e) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [ite_eq_right (Finset.mem_erase.mp he).1]
    rw [hrest, ite_eq_left rfl]
    ring
  -- Biject Ker ×ˢ univ(ZMod p) onto the full space of functions (Fin m)² → ZMod p.
  set dom : Finset (Prod (Prod (Fin m) (Fin m) → ZMod p) (ZMod p)) :=
    Ker ×ˢ (Finset.univ : Finset (ZMod p))
  have hcard : dom.card = (Finset.univ : Finset (Prod (Fin m) (Fin m) → ZMod p)).card := by
    apply Finset.card_bij
      (fun (zy : Prod (Prod (Fin m) (Fin m) → ZMod p) (ZMod p)) (hzy : zy ∈ dom) =>
        fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then zy.1 e₀ + (c e₀)⁻¹ * zy.2 else zy.1 e)
    · intro zy hzy
      exact Finset.mem_univ (fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then zy.1 e₀ + (c e₀)⁻¹ * zy.2 else zy.1 e)
    · intro zy1 hzy1 zy2 hzy2 heq
      have hker1 : L zy1.1 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hzy1).1).2
      have hker2 : L zy2.1 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hzy2).1).2
      have hL1 : L (fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then zy1.1 e₀ + (c e₀)⁻¹ * zy1.2 else zy1.1 e) = zy1.2 := by
        rw [hL_update, hker1, zero_add, ← mul_assoc, mul_inv_cancel₀ he₀, one_mul]
      have hL2 : L (fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then zy2.1 e₀ + (c e₀)⁻¹ * zy2.2 else zy2.1 e) = zy2.2 := by
        rw [hL_update, hker2, zero_add, ← mul_assoc, mul_inv_cancel₀ he₀, one_mul]
      have hy : zy1.2 = zy2.2 := by rw [← hL1, ← hL2, heq]
      have hz : zy1.1 = zy2.1 := by
        funext e
        have he := congrFun heq e
        by_cases h : e = e₀
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl, hy] at he
          exact add_right_cancel he
        · rw [ite_eq_right h, ite_eq_right h] at he
          exact he
      exact Prod.ext hz hy
    · intro z hz
      set z₀ : Prod (Fin m) (Fin m) → ZMod p :=
        fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then z e₀ + (-((c e₀)⁻¹ * L z)) else z e
      have hz₀_ker : z₀ ∈ Ker := by
        have hLz0 : L z₀ = 0 := by
          dsimp only [z₀]
          rw [hL_update]
          have hcancel : c e₀ * -((c e₀)⁻¹ * L z) = -L z := by
            rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ he₀, one_mul]
          rw [hcancel, add_neg_cancel]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hLz0⟩
      have hback : (fun (e : Prod (Fin m) (Fin m)) => if e = e₀ then z₀ e₀ + (c e₀)⁻¹ * L z else z₀ e) = z := by
        funext e
        by_cases h : e = e₀
        · subst h
          dsimp only [z₀]
          rw [ite_eq_left rfl, ite_eq_left rfl]
          ring
        · dsimp only [z₀]
          rw [ite_eq_right h, ite_eq_right h]
      exact ⟨Prod.mk z₀ (L z), Finset.mem_product.mpr ⟨hz₀_ker, Finset.mem_univ (L z)⟩, hback⟩
  rw [Finset.card_product] at hcard
  have hzp : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
  rw [hzp, mul_comm] at hcard
  exact hcard

/-- Evaluates patchHeight on strictly ordered pairs (s < r gives z s r, r < s gives -(z r s)) and
shows antisymmetry patchHeight m p z r s = -(patchHeight m p z s r) for s ≠ r. -/
theorem patchHeight_cases :
    ∀ (m : ℕ), ∀ (p : ℕ), ∀ (z : Fin m → Fin m → ZMod p), ∀ (s : Fin m),
      ∀ (r : Fin m), (Fin.val s < Fin.val r → patchHeight m p z s r = z s r) ∧ (Fin.val r < Fin.val s →
      patchHeight m p z s r = -(z r s)) ∧ (s ≠ r → patchHeight m p z r s = -(patchHeight m p z s r)) :=
      by
  intro m p z s r
  have hlt_case : Fin.val s < Fin.val r → patchHeight m p z s r = z s r := by
    intro hlt
    have hblt : Nat.blt s.val r.val = true := by simp [Nat.blt_eq, hlt]
    simp [patchHeight, hblt]
  have hgt_case : Fin.val r < Fin.val s → patchHeight m p z s r = -(z r s) := by
    intro hgt
    have hblt : Nat.blt s.val r.val = false :=
      Bool.eq_false_iff.mpr (fun (ht : Nat.blt s.val r.val = true) => by rw [Nat.blt_eq] at ht; omega)
    simp [patchHeight, hblt]
  have hswap_case : s ≠ r → patchHeight m p z r s = -(patchHeight m p z s r) := by
    intro hne
    rcases lt_trichotomy s.val r.val with hlt | heq | hgt
    · have h1 : Nat.blt s.val r.val = true := by simp [Nat.blt_eq, hlt]
      have h2 : Nat.blt r.val s.val = false :=
        Bool.eq_false_iff.mpr (fun (ht : Nat.blt r.val s.val = true) => by rw [Nat.blt_eq] at ht; omega)
      simp [patchHeight, h1, h2]
    · exact absurd (Fin.ext heq) hne
    · have h1 : Nat.blt s.val r.val = false :=
        Bool.eq_false_iff.mpr (fun (ht : Nat.blt s.val r.val = true) => by rw [Nat.blt_eq] at ht; omega)
      have h2 : Nat.blt r.val s.val = true := by simp [Nat.blt_eq, hgt]
      simp [patchHeight, h1, h2]
  exact ⟨hlt_case, hgt_case, hswap_case⟩

/-- The linear-form coefficient vector on (Fin m)² representing patchHeight at (s, r), placing the
orientation sign patchOri m s r at patchEdge m s r and 0 elsewhere. -/
noncomputable def patchBasis :
    ∀ (m : ℕ), ∀ (p : ℕ), Fin m → Fin m → Prod (Fin m) (Fin m) → ZMod p :=
  fun (m : ℕ) (p : ℕ) (s : Fin m) (r : Fin m) (e : Prod (Fin m) (Fin m)) =>
    cond (and (Nat.beq (Fin.val (Prod.fst e)) (Fin.val (Prod.fst (patchEdge m s r)))) (Nat.beq (Fin.val
    (Prod.snd e)) (Fin.val (Prod.snd (patchEdge m s r))))) ((patchOri m s r : ℤ) : ZMod p) (0 : ZMod p)

/-- Establishes how patchEdge and patchOri identify ordered pairs up to reversal, and proves that
the inner product of patchBasis m p s r with z equals patchHeight m p z s r for all s ≠ r. -/
theorem patchBasis_props :
    ∀ (m : ℕ), ∀ (p : ℕ), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (r₂ : Fin m), patchEdge m s₁ r₁ = patchEdge m s₂ r₂ → patchOri m s₁ r₁ = patchOri m s₂ r₂ →
      s₁ = s₂ ∧ r₁ = r₂) ∧ (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (r₂ : Fin m), patchEdge m s₁ r₁ = patchEdge m s₂ r₂ → (s₁ = s₂ ∧ r₁ = r₂) ∨ (s₁ = r₂ ∧
      r₁ = s₂)) ∧ (∀ (s : Fin m), ∀ (r : Fin m), ∀ (e : Prod (Fin m) (Fin m)), (e = patchEdge m s r →
      patchBasis m p s r e = (patchOri m s r : ZMod p)) ∧ (e ≠ patchEdge m s r →
      patchBasis m p s r e = (0 : ZMod p))) ∧ (∀ (z : Prod (Fin m) (Fin m) → ZMod p), ∀ (s : Fin m),
      ∀ (r : Fin m), s ≠ r → Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) (fun (e : Prod
      (Fin m) (Fin m)) => patchBasis m p s r e * z e) = patchHeight m p (fun (a : Fin m) (b : Fin m) =>
      z (Prod.mk a b)) s r) := by
  intro m p
  have h1 : ∀ (s₁ r₁ s₂ r₂ : Fin m),
      patchEdge m s₁ r₁ = patchEdge m s₂ r₂ → patchOri m s₁ r₁ = patchOri m s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂ := by
    intro s₁ r₁ s₂ r₂ hedge hori
    dsimp only [patchEdge, patchOri] at hedge hori
    cases h1b : Nat.blt s₁.val r₁.val <;> cases h2b : Nat.blt s₂.val r₂.val
    · simp only [h1b, h2b, cond] at hedge
      exact ⟨congrArg Prod.snd hedge, congrArg Prod.fst hedge⟩
    · simp only [h1b, h2b, cond] at hori; norm_num at hori
    · simp only [h1b, h2b, cond] at hori; norm_num at hori
    · simp only [h1b, h2b, cond] at hedge
      exact ⟨congrArg Prod.fst hedge, congrArg Prod.snd hedge⟩
  have h2 : ∀ (s₁ r₁ s₂ r₂ : Fin m),
      patchEdge m s₁ r₁ = patchEdge m s₂ r₂ → (s₁ = s₂ ∧ r₁ = r₂) ∨ (s₁ = r₂ ∧ r₁ = s₂) := by
    intro s₁ r₁ s₂ r₂ hedge
    dsimp only [patchEdge] at hedge
    cases h1b : Nat.blt s₁.val r₁.val <;> cases h2b : Nat.blt s₂.val r₂.val
    · simp only [h1b, h2b, cond] at hedge
      left; exact ⟨congrArg Prod.snd hedge, congrArg Prod.fst hedge⟩
    · simp only [h1b, h2b, cond] at hedge
      right; exact ⟨congrArg Prod.snd hedge, congrArg Prod.fst hedge⟩
    · simp only [h1b, h2b, cond] at hedge
      right; exact ⟨congrArg Prod.fst hedge, congrArg Prod.snd hedge⟩
    · simp only [h1b, h2b, cond] at hedge
      left; exact ⟨congrArg Prod.fst hedge, congrArg Prod.snd hedge⟩
  have h3 : ∀ (s r : Fin m) (e : Prod (Fin m) (Fin m)),
      (e = patchEdge m s r → patchBasis m p s r e = (patchOri m s r : ZMod p)) ∧
      (e ≠ patchEdge m s r → patchBasis m p s r e = (0 : ZMod p)) := by
    intro s r e
    constructor
    · intro heq
      rw [heq]
      dsimp only [patchBasis]
      simp [Nat.beq_refl]
    · intro hne
      have hfalse : and (Nat.beq e.1.val (patchEdge m s r).1.val) (Nat.beq e.2.val (patchEdge m s r).2.val) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        rcases Bool.and_eq_true_iff.mp ht with ⟨ht1, ht2⟩
        have hv1 : e.1.val = (patchEdge m s r).1.val := Nat.eq_of_beq_eq_true ht1
        have hv2 : e.2.val = (patchEdge m s r).2.val := Nat.eq_of_beq_eq_true ht2
        exact hne (Prod.ext (Fin.ext hv1) (Fin.ext hv2))
      dsimp only [patchBasis]
      rw [hfalse]
      rfl
  have h4 : ∀ (z : Prod (Fin m) (Fin m) → ZMod p) (s r : Fin m), s ≠ r →
      Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) (fun (e : Prod (Fin m) (Fin m)) => patchBasis m p s r e * z e) =
        patchHeight m p (fun (a : Fin m) (b : Fin m) => z (Prod.mk a b)) s r := by
    intro z s r hne
    have hsum : Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m)))
        (fun (e : Prod (Fin m) (Fin m)) => patchBasis m p s r e * z e) =
        (patchOri m s r : ZMod p) * z (patchEdge m s r) := by
      have hterm : ∀ (e : Prod (Fin m) (Fin m)),
          patchBasis m p s r e * z e =
            if e = patchEdge m s r then (patchOri m s r : ZMod p) * z (patchEdge m s r) else 0 := by
        intro e
        by_cases he : e = patchEdge m s r
        · rw [ite_eq_left he, (h3 s r e).1 he, he]
        · rw [ite_eq_right he, (h3 s r e).2 he, zero_mul]
      simp_rw [hterm]
      simp
    rw [hsum]
    rcases lt_trichotomy s.val r.val with hlt | heq | hgt
    · rw [(patchHeight_cases m p (fun (a : Fin m) (b : Fin m) => z (Prod.mk a b)) s r).1 hlt]
      have hblt : Nat.blt s.val r.val = true := by simp [Nat.blt_eq, hlt]
      simp [patchEdge, patchOri, hblt]
    · exact absurd (Fin.ext heq) hne
    · rw [(patchHeight_cases m p (fun (a : Fin m) (b : Fin m) => z (Prod.mk a b)) s r).2.1 hgt]
      have hblt : Nat.blt s.val r.val = false :=
        Bool.eq_false_iff.mpr (fun (ht : Nat.blt s.val r.val = true) => by rw [Nat.blt_eq] at ht; omega)
      simp [patchEdge, patchOri, hblt]
  exact ⟨h1, h2, h3, h4⟩

/-- For an odd prime p and distinct ordered pairs (s₁, r₁) ≠ (s₂, r₂) in Fin m with s₁ ≠ r₁ and s₂ ≠
r₂, the linear form patchBasis s₁ r₁ - patchBasis s₂ r₂ has a nonzero coefficient in ZMod p. -/
theorem patchForm1_nonzero :
    ∀ (m : ℕ), ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) →
      ∃ (e : Prod (Fin m) (Fin m)), patchBasis m p s₁ r₁ e - patchBasis m p s₂ r₂ e ≠ (0 : ZMod p) := by
  intro m p hp hp2 s₁ r₁ s₂ r₂ hne1 hne2 hdiff
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hprops := patchBasis_props m p
  have h2nz : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime p hp hp2
  have hori_nz : (patchOri m s₁ r₁ : ZMod p) ≠ 0 := by
    dsimp only [patchOri]
    cases Nat.blt s₁.val r₁.val <;> simp
  have hne_coeff : patchBasis m p s₁ r₁ (patchEdge m s₁ r₁) - patchBasis m p s₂ r₂ (patchEdge m s₁ r₁) ≠ (0 : ZMod p) := by
    rw [(hprops.2.2.1 s₁ r₁ (patchEdge m s₁ r₁)).1 rfl]
    by_cases hedge : patchEdge m s₁ r₁ = patchEdge m s₂ r₂
    · rw [(hprops.2.2.1 s₂ r₂ (patchEdge m s₁ r₁)).1 hedge]
      rcases hprops.2.1 s₁ r₁ s₂ r₂ hedge with ⟨hs, hr⟩ | ⟨hs, hr⟩
      · exact (hdiff.elim (fun (h : s₁ ≠ s₂) => h hs) (fun (h : r₁ ≠ r₂) => h hr)).elim
      · have hori_opp : patchOri m s₂ r₂ = -(patchOri m s₁ r₁) := by
          dsimp only [patchOri]
          rw [← hs, ← hr]
          rcases lt_trichotomy s₁.val r₁.val with hlt | heq | hgt
          · have hb1 : Nat.blt s₁.val r₁.val = true := by simp [Nat.blt_eq, hlt]
            have hb2 : Nat.blt r₁.val s₁.val = false :=
              Bool.eq_false_iff.mpr (fun (ht : Nat.blt r₁.val s₁.val = true) => by rw [Nat.blt_eq] at ht; omega)
            simp [hb1, hb2]
          · exact absurd (Fin.ext heq) hne1
          · have hb1 : Nat.blt s₁.val r₁.val = false :=
              Bool.eq_false_iff.mpr (fun (ht : Nat.blt s₁.val r₁.val = true) => by rw [Nat.blt_eq] at ht; omega)
            have hb2 : Nat.blt r₁.val s₁.val = true := by simp [Nat.blt_eq, hgt]
            simp [hb1, hb2]
        rw [hori_opp]
        push_cast
        have hsub : (patchOri m s₁ r₁ : ZMod p) - -(patchOri m s₁ r₁ : ZMod p) =
            (2 : ZMod p) * (patchOri m s₁ r₁ : ZMod p) := by ring
        rw [hsub]
        exact mul_ne_zero h2nz hori_nz
    · rw [(hprops.2.2.1 s₂ r₂ (patchEdge m s₁ r₁)).2 hedge, sub_zero]
      exact hori_nz
  exact ⟨patchEdge m s₁ r₁, hne_coeff⟩

/-- For a prime p ≥ 5 and non-canceling ordered pairs (e₁, f₁) and (e₂, f₂) of distinct elements of
Fin m that are neither equal nor swaps of one another, the 4-term linear form patchBasis e₁ +
patchBasis f₁ - patchBasis e₂ - patchBasis f₂ has a nonzero coefficient in ZMod p. -/
theorem patchForm3_nonzero :
    ∀ (m : ℕ), ∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (r₁ : Fin m),
      ∀ (r₁' : Fin m), ∀ (s₂ : Fin m), ∀ (t₂ : Fin m), ∀ (r₂ : Fin m), ∀ (r₂' : Fin m), r₁ ≠ s₁ →
      r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ → ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) → ¬ ((s₁ = s₂ ∧
      r₁ = r₂) ∧ (t₁ = t₂ ∧ r₁' = r₂')) → ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      ∃ (e : Prod (Fin m) (Fin m)), patchBasis m p s₁ r₁ e + patchBasis m p t₁ r₁' e -
      patchBasis m p s₂ r₂ e - patchBasis m p t₂ r₂' e ≠ (0 : ZMod p) := by
  intro m p hp hp5 s1 t1 r1 r1' s2 t2 r2 r2' hr1 hr1' hr2 hr2' hns1 hns2 hneq1 hneq2
  have hprops := patchBasis_props m p
  -- Represent the coefficient at each e as the ZMod p cast of an integer g1 e - g2 e in [-4, 4].
  set g1 : Prod (Fin m) (Fin m) → ℤ := fun (e : Prod (Fin m) (Fin m)) =>
    (if e = patchEdge m s1 r1 then patchOri m s1 r1 else (0 : ℤ)) +
    (if e = patchEdge m t1 r1' then patchOri m t1 r1' else (0 : ℤ))
  set g2 : Prod (Fin m) (Fin m) → ℤ := fun (e : Prod (Fin m) (Fin m)) =>
    (if e = patchEdge m s2 r2 then patchOri m s2 r2 else (0 : ℤ)) +
    (if e = patchEdge m t2 r2' then patchOri m t2 r2' else (0 : ℤ))
  have hbasis_ite : ∀ (a b : Fin m) (e : Prod (Fin m) (Fin m)),
      patchBasis m p a b e = (((if e = patchEdge m a b then patchOri m a b else (0 : ℤ)) : ℤ) : ZMod p) := by
    intro a b e
    by_cases he : e = patchEdge m a b
    · rw [ite_eq_left he, (hprops.2.2.1 a b e).1 he]
    · rw [ite_eq_right he, (hprops.2.2.1 a b e).2 he, Int.cast_zero]
  have hcast_eq : ∀ (e : Prod (Fin m) (Fin m)),
      patchBasis m p s1 r1 e + patchBasis m p t1 r1' e - patchBasis m p s2 r2 e - patchBasis m p t2 r2' e =
        ((g1 e - g2 e : ℤ) : ZMod p) := by
    intro e
    rw [hbasis_ite s1 r1 e, hbasis_ite t1 r1' e, hbasis_ite s2 r2 e, hbasis_ite t2 r2' e]
    dsimp only [g1, g2]
    push_cast
    ring
  have hori_pm : ∀ (a b : Fin m), patchOri m a b = (1 : ℤ) ∨ patchOri m a b = -(1 : ℤ) := by
    intro a b
    dsimp only [patchOri]
    cases Nat.blt a.val b.val
    · right; rfl
    · left; rfl
  have hint_zero : ∀ (k : ℤ), -(4 : ℤ) ≤ k → k ≤ (4 : ℤ) → (k : ZMod p) = (0 : ZMod p) → k = 0 := by
    intro k hlo hhi hk0
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk0 with ⟨q, hq⟩
    have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    by_cases hq0 : q = 0
    · rw [hq, hq0, mul_zero]
    · rcases lt_or_gt_of_ne hq0 with hneg | hpos
      · have hqle : q ≤ -1 := by omega
        nlinarith
      · have hqge : 1 ≤ q := by omega
        nlinarith
  by_contra hall
  push Not at hall
  have hg_eq : ∀ (e : Prod (Fin m) (Fin m)), g1 e = g2 e := by
    intro e
    have h0 : ((g1 e - g2 e : ℤ) : ZMod p) = 0 := by rw [← hcast_eq e]; exact hall e
    have h1 := hori_pm s1 r1; have h2 := hori_pm t1 r1'
    have h3 := hori_pm s2 r2; have h4 := hori_pm t2 r2'
    have hlo : -(4 : ℤ) ≤ g1 e - g2 e := by
      dsimp only [g1, g2]
      by_cases ha : e = patchEdge m s1 r1 <;> by_cases hb : e = patchEdge m t1 r1' <;>
        by_cases hc : e = patchEdge m s2 r2 <;> by_cases hd : e = patchEdge m t2 r2' <;>
        simp [ha, hb, hc, hd] <;> omega
    have hhi : g1 e - g2 e ≤ (4 : ℤ) := by
      dsimp only [g1, g2]
      by_cases ha : e = patchEdge m s1 r1 <;> by_cases hb : e = patchEdge m t1 r1' <;>
        by_cases hc : e = patchEdge m s2 r2 <;> by_cases hd : e = patchEdge m t2 r2' <;>
        simp [ha, hb, hc, hd] <;> omega
    have hdiff0 := hint_zero (g1 e - g2 e) hlo hhi h0
    omega
  -- Compare supports and signs of g1 and g2.
  by_cases hsame1 : patchEdge m s1 r1 = patchEdge m t1 r1'
  · rcases hprops.2.1 s1 r1 t1 r1' hsame1 with ⟨hst, hrr⟩ | ⟨hst, hrr⟩
    · have hori_eq : patchOri m t1 r1' = patchOri m s1 r1 := by rw [← hst, ← hrr]
      have hg1_val : g1 (patchEdge m s1 r1) = 2 * patchOri m s1 r1 := by
        dsimp only [g1]
        rw [ite_eq_left rfl, ite_eq_left hsame1, hori_eq]; ring
      have hg2_val : g2 (patchEdge m s1 r1) = 2 * patchOri m s1 r1 :=
        (hg_eq (patchEdge m s1 r1)).symm.trans hg1_val
      have ho1 := hori_pm s1 r1; have ho2 := hori_pm s2 r2; have ho3 := hori_pm t2 r2'
      have hboth :
          (patchEdge m s1 r1 = patchEdge m s2 r2 ∧ patchOri m s2 r2 = patchOri m s1 r1) ∧
          (patchEdge m s1 r1 = patchEdge m t2 r2' ∧ patchOri m t2 r2' = patchOri m s1 r1) := by
        dsimp only [g2] at hg2_val
        by_cases ha : patchEdge m s1 r1 = patchEdge m s2 r2 <;>
          by_cases hb : patchEdge m s1 r1 = patchEdge m t2 r2'
        · rw [ite_eq_left ha, ite_eq_left hb] at hg2_val; exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
        · rw [ite_eq_left ha, ite_eq_right hb] at hg2_val; omega
        · rw [ite_eq_right ha, ite_eq_left hb] at hg2_val; omega
        · rw [ite_eq_right ha, ite_eq_right hb] at hg2_val; omega
      exact hneq1 ⟨hprops.1 s1 r1 s2 r2 hboth.1.1 hboth.1.2.symm,
                   hprops.1 t1 r1' t2 r2' (hsame1.symm.trans hboth.2.1) (hori_eq.trans hboth.2.2.symm)⟩
    · exact hns1 ⟨hrr.symm, hst.symm⟩
  · have hg1_e1 : g1 (patchEdge m s1 r1) = patchOri m s1 r1 := by
      dsimp only [g1]; rw [ite_eq_left rfl, ite_eq_right hsame1, add_zero]
    have hg1_f1 : g1 (patchEdge m t1 r1') = patchOri m t1 r1' := by
      dsimp only [g1]; rw [ite_eq_right (Ne.symm hsame1), ite_eq_left rfl, zero_add]
    have hsame2 : patchEdge m s2 r2 ≠ patchEdge m t2 r2' := by
      intro hsame2
      rcases hprops.2.1 s2 r2 t2 r2' hsame2 with ⟨hst, hrr⟩ | ⟨hst, hrr⟩
      · have hori_eq : patchOri m t2 r2' = patchOri m s2 r2 := by rw [← hst, ← hrr]
        have hg2_val : g2 (patchEdge m s2 r2) = 2 * patchOri m s2 r2 := by
          dsimp only [g2]; rw [ite_eq_left rfl, ite_eq_left hsame2, hori_eq]; ring
        have hg1_val : g1 (patchEdge m s2 r2) = 2 * patchOri m s2 r2 :=
          (hg_eq (patchEdge m s2 r2)).trans hg2_val
        have ho1 := hori_pm s1 r1; have ho2 := hori_pm t1 r1'; have ho3 := hori_pm s2 r2
        dsimp only [g1] at hg1_val
        by_cases ha : patchEdge m s2 r2 = patchEdge m s1 r1 <;>
          by_cases hb : patchEdge m s2 r2 = patchEdge m t1 r1'
        · exact hsame1 (ha.symm.trans hb)
        · rw [ite_eq_left ha, ite_eq_right hb] at hg1_val; omega
        · rw [ite_eq_right ha, ite_eq_left hb] at hg1_val; omega
        · rw [ite_eq_right ha, ite_eq_right hb] at hg1_val; omega
      · exact hns2 ⟨hrr.symm, hst.symm⟩
    have hg2_e1 : g2 (patchEdge m s1 r1) = patchOri m s1 r1 :=
      (hg_eq (patchEdge m s1 r1)).symm.trans hg1_e1
    have hg2_f1 : g2 (patchEdge m t1 r1') = patchOri m t1 r1' :=
      (hg_eq (patchEdge m t1 r1')).symm.trans hg1_f1
    have ho_nz : ∀ (a b : Fin m), patchOri m a b ≠ 0 := by
      intro a b; rcases hori_pm a b with h1 | hm1 <;> omega
    have he1_in : patchEdge m s1 r1 = patchEdge m s2 r2 ∨ patchEdge m s1 r1 = patchEdge m t2 r2' := by
      by_contra hnot
      push Not at hnot
      have hzero : g2 (patchEdge m s1 r1) = 0 := by
        dsimp only [g2]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2, add_zero]
      exact ho_nz s1 r1 (hg2_e1.symm.trans hzero)
    have hf1_in : patchEdge m t1 r1' = patchEdge m s2 r2 ∨ patchEdge m t1 r1' = patchEdge m t2 r2' := by
      by_contra hnot
      push Not at hnot
      have hzero : g2 (patchEdge m t1 r1') = 0 := by
        dsimp only [g2]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2, add_zero]
      exact ho_nz t1 r1' (hg2_f1.symm.trans hzero)
    rcases he1_in with he1_e2 | he1_f2
    · have hf1_f2 : patchEdge m t1 r1' = patchEdge m t2 r2' :=
        hf1_in.resolve_left (fun (hf : patchEdge m t1 r1' = patchEdge m s2 r2) => hsame1 (he1_e2.trans hf.symm))
      have hori_e : patchOri m s1 r1 = patchOri m s2 r2 := by
        dsimp only [g2] at hg2_e1
        rw [ite_eq_left he1_e2, ite_eq_right (by rw [he1_e2]; exact hsame2), add_zero] at hg2_e1
        exact hg2_e1.symm
      have hori_f : patchOri m t1 r1' = patchOri m t2 r2' := by
        dsimp only [g2] at hg2_f1
        rw [ite_eq_right (by rw [hf1_f2]; exact Ne.symm hsame2), ite_eq_left hf1_f2, zero_add] at hg2_f1
        exact hg2_f1.symm
      exact hneq1 ⟨hprops.1 s1 r1 s2 r2 he1_e2 hori_e, hprops.1 t1 r1' t2 r2' hf1_f2 hori_f⟩
    · have hf1_e2 : patchEdge m t1 r1' = patchEdge m s2 r2 :=
        hf1_in.resolve_right (fun (hf : patchEdge m t1 r1' = patchEdge m t2 r2') => hsame1 (he1_f2.trans hf.symm))
      have hori_e : patchOri m s1 r1 = patchOri m t2 r2' := by
        dsimp only [g2] at hg2_e1
        rw [ite_eq_right (by rw [he1_f2]; exact Ne.symm hsame2), ite_eq_left he1_f2, zero_add] at hg2_e1
        exact hg2_e1.symm
      have hori_f : patchOri m t1 r1' = patchOri m s2 r2 := by
        dsimp only [g2] at hg2_f1
        rw [ite_eq_left hf1_e2, ite_eq_right (by rw [hf1_e2]; exact hsame2), add_zero] at hg2_f1
        exact hg2_f1.symm
      exact hneq2 ⟨hprops.1 s1 r1 t2 r2' he1_f2 hori_e, hprops.1 t1 r1' s2 r2 hf1_e2 hori_f⟩

/-- For a prime p and nonzero scalars k₁, k₂, k₃ in ZMod p with pairwise distinct indices t₁, t₂, t₃
in Fin m and arbitrary indices r₁, r₂, r₃ in Fin m, the 3-term linear combination k₁ * patchBasis t₁
r₁ + k₂ * patchBasis t₂ r₂ + k₃ * patchBasis t₃ r₃ has a nonzero coefficient in ZMod p. -/
theorem patchForm4_nonzero :
    ∀ (m : ℕ), ∀ (p : ℕ), Nat.Prime p → ∀ (k₁ : ZMod p), ∀ (k₂ : ZMod p),
      ∀ (k₃ : ZMod p), k₁ ≠ (0 : ZMod p) → k₂ ≠ (0 : ZMod p) → k₃ ≠ (0 : ZMod p) → ∀ (t₁ : Fin m),
      ∀ (t₂ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m), ∀ (r₃ : Fin m), t₁ ≠ t₂ →
      t₁ ≠ t₃ → t₂ ≠ t₃ → ∃ (e : Prod (Fin m) (Fin m)), k₁ * patchBasis m p t₁ r₁ e + k₂ *
      patchBasis m p t₂ r₂ e + k₃ * patchBasis m p t₃ r₃ e ≠ (0 : ZMod p) := by
  intro m p hp k1 k2 k3 hk1 hk2 hk3 t1 t2 t3 r1 r2 r3 ht12 ht13 ht23
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hprops := patchBasis_props m p
  -- Three pairs with distinct first coordinates cannot share a single undirected edge.
  have hnot_all_eq : ¬ (patchEdge m t1 r1 = patchEdge m t2 r2 ∧ patchEdge m t1 r1 = patchEdge m t3 r3) := by
    rintro ⟨h12, h13⟩
    rcases hprops.2.1 t1 r1 t2 r2 h12 with ⟨heq, hrr⟩ | ⟨ht1r2, hr1t2⟩
    · exact ht12 heq
    · rcases hprops.2.1 t1 r1 t3 r3 h13 with ⟨heq, hrr⟩ | ⟨ht1r3, hr1t3⟩
      · exact ht13 heq
      · exact ht23 (hr1t2.symm.trans hr1t3)
  have hori_nz : ∀ (a b : Fin m), (patchOri m a b : ZMod p) ≠ 0 := by
    intro a b
    dsimp only [patchOri]
    cases Nat.blt a.val b.val <;> simp
  -- Pick whichever undirected edge is distinct from the other two.
  by_cases h12 : patchEdge m t1 r1 = patchEdge m t2 r2
  · have h31 : patchEdge m t3 r3 ≠ patchEdge m t1 r1 := fun (heq : patchEdge m t3 r3 = patchEdge m t1 r1) => hnot_all_eq ⟨h12, heq.symm⟩
    have h32 : patchEdge m t3 r3 ≠ patchEdge m t2 r2 := fun (heq : patchEdge m t3 r3 = patchEdge m t2 r2) => h31 (heq.trans h12.symm)
    have hval : k1 * patchBasis m p t1 r1 (patchEdge m t3 r3) +
        k2 * patchBasis m p t2 r2 (patchEdge m t3 r3) +
        k3 * patchBasis m p t3 r3 (patchEdge m t3 r3) = k3 * (patchOri m t3 r3 : ZMod p) := by
      rw [(hprops.2.2.1 t1 r1 (patchEdge m t3 r3)).2 h31,
          (hprops.2.2.1 t2 r2 (patchEdge m t3 r3)).2 h32,
          (hprops.2.2.1 t3 r3 (patchEdge m t3 r3)).1 rfl]
      ring
    exact ⟨patchEdge m t3 r3, by rw [hval]; exact mul_ne_zero hk3 (hori_nz t3 r3)⟩
  · by_cases h13 : patchEdge m t1 r1 = patchEdge m t3 r3
    · have h21 : patchEdge m t2 r2 ≠ patchEdge m t1 r1 := Ne.symm h12
      have h23 : patchEdge m t2 r2 ≠ patchEdge m t3 r3 := fun (heq : patchEdge m t2 r2 = patchEdge m t3 r3) => h21 (heq.trans h13.symm)
      have hval : k1 * patchBasis m p t1 r1 (patchEdge m t2 r2) +
          k2 * patchBasis m p t2 r2 (patchEdge m t2 r2) +
          k3 * patchBasis m p t3 r3 (patchEdge m t2 r2) = k2 * (patchOri m t2 r2 : ZMod p) := by
        rw [(hprops.2.2.1 t1 r1 (patchEdge m t2 r2)).2 h21,
            (hprops.2.2.1 t2 r2 (patchEdge m t2 r2)).1 rfl,
            (hprops.2.2.1 t3 r3 (patchEdge m t2 r2)).2 h23]
        ring
      exact ⟨patchEdge m t2 r2, by rw [hval]; exact mul_ne_zero hk2 (hori_nz t2 r2)⟩
    · have hval : k1 * patchBasis m p t1 r1 (patchEdge m t1 r1) +
          k2 * patchBasis m p t2 r2 (patchEdge m t1 r1) +
          k3 * patchBasis m p t3 r3 (patchEdge m t1 r1) = k1 * (patchOri m t1 r1 : ZMod p) := by
        rw [(hprops.2.2.1 t1 r1 (patchEdge m t1 r1)).1 rfl,
            (hprops.2.2.1 t2 r2 (patchEdge m t1 r1)).2 h12,
            (hprops.2.2.1 t3 r3 (patchEdge m t1 r1)).2 h13]
        ring
      exact ⟨patchEdge m t1 r1, by rw [hval]; exact mul_ne_zero hk1 (hori_nz t1 r1)⟩

/-- For m ≥ 2, a prime p ≥ 3 m^7, and t₀ in ZMod p with nonzero slopes u_s = t₀ + s, there exist
patch heights z : Fin m → Fin m → ZMod p avoiding all distinctness, 3-way Z + Z collision, and 3-way
P* + Z collision linear forms. -/
theorem exists_patch_heights :
    ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ), Nat.Prime p → 3 * m ^ 7 ≤ p →
      ∀ (t₀ : ZMod p), (∀ (s : Fin m), t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p)) → ∃ (z : Fin m →
      Fin m → ZMod p), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m), ∀ (r₂ : Fin m), s₁ ≠ r₁ →
      s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) → patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) ∧
      (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (r₁ : Fin m), ∀ (r₁' : Fin m), ∀ (s₂ : Fin m),
      ∀ (t₂ : Fin m), ∀ (r₂ : Fin m), ∀ (r₂' : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → r₁ ≠ s₁ → r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ →
      ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) → ¬ ((s₁ = s₂ ∧ r₁ = r₂) ∧ (t₁ = t₂ ∧
      r₁' = r₂')) → ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      patchHeight m p z s₁ r₁ + patchHeight m p z t₁ r₁' ≠ patchHeight m p z s₂ r₂ +
      patchHeight m p z t₂ r₂') ∧ (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (t₂ : Fin m), ∀ (s₃ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₃ : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (t₀ + (Fin.val s₂ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ + (ZMod.inv p (t₀ +
      (Fin.val s₃ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ +
      (ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p)) - ZMod.inv p (t₀ +
      (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p)) := by
  intro m hm p hp hp_ge t₀ hu_nz
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hm_ne0 : NeZero m := ⟨by omega⟩
  have hm7_ge : 128 ≤ m ^ 7 := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ m ^ 7 := Nat.pow_le_pow_left hm 7
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by omega
  have hm_lt_p : m < p := by
    have hm_le : m ≤ m ^ 7 := Nat.le_self_pow (by omega : 7 ≠ 0) m
    omega
  have hprops := patchBasis_props m p
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  have hu_inv_inj : Function.Injective (fun (s : Fin m) => ZMod.inv p (u s)) := by
    intro s1 s2 heq
    have hu_eq : u s1 = u s2 := inv_injective heq
    have hcast : (s1.val : ZMod p) = (s2.val : ZMod p) := add_left_cancel hu_eq
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt (lt_trans s1.isLt hm_lt_p),
        ← ZMod.val_natCast_of_lt (lt_trans s2.isLt hm_lt_p), hcast]
  -- Partner map sending (h, s) to the unique t ∈ Fin m with s + t ≡ h (mod m).
  set partner : ZMod m → Fin m → Fin m := fun (h : ZMod m) (s : Fin m) =>
    Fin.mk (ZMod.val (h - (s.val : ZMod m))) (ZMod.val_lt (h - (s.val : ZMod m)))
  have hpartner_eq : ∀ (h : ZMod m) (s t : Fin m),
      ((s.val + t.val : ℕ) : ZMod m) = h → t = partner h s := by
    intro h s t hst
    have ht_cast : (t.val : ZMod m) = h - (s.val : ZMod m) := by
      have hsum : (s.val : ZMod m) + (t.val : ZMod m) = h := by simpa [Nat.cast_add] using hst
      exact eq_sub_of_add_eq' hsum
    apply Fin.ext
    dsimp only [partner]
    rw [← ht_cast, ZMod.val_natCast_of_lt t.isLt]
  have hpartner_inj : ∀ (h : ZMod m), Function.Injective (partner h) := by
    intro h s1 s2 heq
    have hval : ZMod.val (h - (s1.val : ZMod m)) = ZMod.val (h - (s2.val : ZMod m)) :=
      congrArg Fin.val heq
    have hsub : h - (s1.val : ZMod m) = h - (s2.val : ZMod m) := by
      rw [← ZMod.natCast_zmod_val (h - (s1.val : ZMod m)),
          ← ZMod.natCast_zmod_val (h - (s2.val : ZMod m)), hval]
    have hs_cast : (s1.val : ZMod m) = (s2.val : ZMod m) := by linear_combination -hsub
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt s1.isLt, ← ZMod.val_natCast_of_lt s2.isLt, hs_cast]
  -- Ambient space V and kernel helper.
  set V := (Finset.univ : Finset (Prod (Fin m) (Fin m) → ZMod p))
  set KerOf : (Prod (Fin m) (Fin m) → ZMod p) → Finset (Prod (Fin m) (Fin m) → ZMod p) :=
    fun (c : Prod (Fin m) (Fin m) → ZMod p) =>
      Finset.filter (fun (z : Prod (Fin m) (Fin m) → ZMod p) =>
        Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) (fun (e : Prod (Fin m) (Fin m)) => c e * z e) = 0) V
  have hker_card : ∀ (c : Prod (Fin m) (Fin m) → ZMod p), (∃ (e : Prod (Fin m) (Fin m)), c e ≠ 0) →
      p * (KerOf c).card = V.card := by
    intro c hc
    have hmul := zmod_linearForm_ker_card_mul m p hp c hc
    have hset : Set.ofPred (fun (z : Prod (Fin m) (Fin m) → ZMod p) =>
        Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m))) (fun (e : Prod (Fin m) (Fin m)) => c e * z e) = 0) =
        (KerOf c : Set (Prod (Fin m) (Fin m) → ZMod p)) := by
      ext z; simp [KerOf, V]
    rw [hset, Set.ncard_coe_finset, ← Finset.coe_univ, Set.ncard_coe_finset] at hmul
    exact hmul
  -- Define the three finite families of nonzero linear forms I1, I3, I4.
  set I1 := Finset.filter
    (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) =>
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ (q.1.1 ≠ q.2.1 ∨ q.1.2 ≠ q.2.2))
    (Finset.univ : Finset (Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))))
  set c1 : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m)) → (Prod (Fin m) (Fin m) → ZMod p) :=
    fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) (e : Prod (Fin m) (Fin m)) =>
      patchBasis m p q.1.1 q.1.2 e - patchBasis m p q.2.1 q.2.2 e
  set I3 := Finset.filter
    (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) =>
      q.2.1.2.1 ≠ q.2.1.1 ∧ q.2.1.2.2 ≠ partner q.1 q.2.1.1 ∧
      q.2.2.2.1 ≠ q.2.2.1 ∧ q.2.2.2.2 ≠ partner q.1 q.2.2.1 ∧
      ¬ (partner q.1 q.2.1.1 = q.2.1.2.1 ∧ q.2.1.2.2 = q.2.1.1) ∧
      ¬ (partner q.1 q.2.2.1 = q.2.2.2.1 ∧ q.2.2.2.2 = q.2.2.1) ∧
      ¬ ((q.2.1.1 = q.2.2.1 ∧ q.2.1.2.1 = q.2.2.2.1) ∧ (partner q.1 q.2.1.1 = partner q.1 q.2.2.1 ∧ q.2.1.2.2 = q.2.2.2.2)) ∧
      ¬ ((q.2.1.1 = partner q.1 q.2.2.1 ∧ q.2.1.2.1 = q.2.2.2.2) ∧ (partner q.1 q.2.1.1 = q.2.2.1 ∧ q.2.1.2.2 = q.2.2.2.1)))
    (Finset.univ : Finset (Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))))
  set c3 : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m)))) →
      (Prod (Fin m) (Fin m) → ZMod p) :=
    fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m)))))
        (e : Prod (Fin m) (Fin m)) =>
      patchBasis m p q.2.1.1 q.2.1.2.1 e + patchBasis m p (partner q.1 q.2.1.1) q.2.1.2.2 e -
      patchBasis m p q.2.2.1 q.2.2.2.1 e - patchBasis m p (partner q.1 q.2.2.1) q.2.2.2.2 e
  set I4 := Finset.filter
    (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) =>
      q.2.1.1 ≠ q.2.1.2.1 ∧ q.2.1.1 ≠ q.2.1.2.2 ∧ q.2.1.2.1 ≠ q.2.1.2.2 ∧
      q.2.2.1 ≠ partner q.1 q.2.1.1 ∧ q.2.2.2.1 ≠ partner q.1 q.2.1.2.1 ∧ q.2.2.2.2 ≠ partner q.1 q.2.1.2.2)
    (Finset.univ : Finset (Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))))
  set c4 : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m)))) →
      (Prod (Fin m) (Fin m) → ZMod p) :=
    fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m)))))
        (e : Prod (Fin m) (Fin m)) =>
      (ZMod.inv p (u q.2.1.2.1) - ZMod.inv p (u q.2.1.2.2)) * patchBasis m p (partner q.1 q.2.1.1) q.2.2.1 e +
      (ZMod.inv p (u q.2.1.2.2) - ZMod.inv p (u q.2.1.1)) * patchBasis m p (partner q.1 q.2.1.2.1) q.2.2.2.1 e +
      (ZMod.inv p (u q.2.1.1) - ZMod.inv p (u q.2.1.2.1)) * patchBasis m p (partner q.1 q.2.1.2.2) q.2.2.2.2 e
  -- Union bound: p * |B1 ∪ B3 ∪ B4| ≤ (|I1| + |I3| + |I4|) * |V| < p * |V|.
  set B1 := I1.biUnion (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => KerOf (c1 q))
  set B3 := I3.biUnion (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => KerOf (c3 q))
  set B4 := I4.biUnion (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => KerOf (c4 q))
  set Bad := B1 ∪ (B3 ∪ B4)
  have hB1 : p * B1.card ≤ I1.card * V.card := by
    calc p * B1.card
        ≤ p * Finset.sum I1 (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => (KerOf (c1 q)).card) :=
          Nat.mul_le_mul_left p Finset.card_biUnion_le
      _ = Finset.sum I1 (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => p * (KerOf (c1 q)).card) :=
          Finset.mul_sum I1 (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => (KerOf (c1 q)).card) p
      _ = Finset.sum I1 (fun (q : Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m))) => V.card) := by
          apply Finset.sum_congr rfl
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨hne1, hne2, hdiff⟩
          exact hker_card (c1 q) (patchForm1_nonzero m p hp hp2 q.1.1 q.1.2 q.2.1 q.2.2 hne1 hne2 hdiff)
      _ = I1.card * V.card := by simp
  have hB3 : p * B3.card ≤ I3.card * V.card := by
    calc p * B3.card
        ≤ p * Finset.sum I3 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => (KerOf (c3 q)).card) :=
          Nat.mul_le_mul_left p Finset.card_biUnion_le
      _ = Finset.sum I3 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => p * (KerOf (c3 q)).card) :=
          Finset.mul_sum I3 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => (KerOf (c3 q)).card) p
      _ = Finset.sum I3 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => V.card) := by
          apply Finset.sum_congr rfl
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨hr1, hr1', hr2, hr2', hns1, hns2, hneq1, hneq2⟩
          exact hker_card (c3 q) (patchForm3_nonzero m p hp hp5 q.2.1.1 (partner q.1 q.2.1.1) q.2.1.2.1 q.2.1.2.2
            q.2.2.1 (partner q.1 q.2.2.1) q.2.2.2.1 q.2.2.2.2 hr1 hr1' hr2 hr2' hns1 hns2 hneq1 hneq2)
      _ = I3.card * V.card := by simp
  have hB4 : p * B4.card ≤ I4.card * V.card := by
    calc p * B4.card
        ≤ p * Finset.sum I4 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => (KerOf (c4 q)).card) :=
          Nat.mul_le_mul_left p Finset.card_biUnion_le
      _ = Finset.sum I4 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => p * (KerOf (c4 q)).card) :=
          Finset.mul_sum I4 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => (KerOf (c4 q)).card) p
      _ = Finset.sum I4 (fun (q : Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m))))) => V.card) := by
          apply Finset.sum_congr rfl
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨hs12, hs13, hs23, hr1, hr2, hr3⟩
          have hk1 : ZMod.inv p (u q.2.1.2.1) - ZMod.inv p (u q.2.1.2.2) ≠ 0 :=
            sub_ne_zero.mpr (fun (heq : ZMod.inv p (u q.2.1.2.1) = ZMod.inv p (u q.2.1.2.2)) => hs23 (hu_inv_inj heq))
          have hk2 : ZMod.inv p (u q.2.1.2.2) - ZMod.inv p (u q.2.1.1) ≠ 0 :=
            sub_ne_zero.mpr (fun (heq : ZMod.inv p (u q.2.1.2.2) = ZMod.inv p (u q.2.1.1)) => hs13 (hu_inv_inj heq).symm)
          have hk3 : ZMod.inv p (u q.2.1.1) - ZMod.inv p (u q.2.1.2.1) ≠ 0 :=
            sub_ne_zero.mpr (fun (heq : ZMod.inv p (u q.2.1.1) = ZMod.inv p (u q.2.1.2.1)) => hs12 (hu_inv_inj heq))
          have ht12 : partner q.1 q.2.1.1 ≠ partner q.1 q.2.1.2.1 :=
            fun (heq : partner q.1 q.2.1.1 = partner q.1 q.2.1.2.1) => hs12 (hpartner_inj q.1 heq)
          have ht13 : partner q.1 q.2.1.1 ≠ partner q.1 q.2.1.2.2 :=
            fun (heq : partner q.1 q.2.1.1 = partner q.1 q.2.1.2.2) => hs13 (hpartner_inj q.1 heq)
          have ht23 : partner q.1 q.2.1.2.1 ≠ partner q.1 q.2.1.2.2 :=
            fun (heq : partner q.1 q.2.1.2.1 = partner q.1 q.2.1.2.2) => hs23 (hpartner_inj q.1 heq)
          exact hker_card (c4 q) (patchForm4_nonzero m p hp
            (ZMod.inv p (u q.2.1.2.1) - ZMod.inv p (u q.2.1.2.2))
            (ZMod.inv p (u q.2.1.2.2) - ZMod.inv p (u q.2.1.1))
            (ZMod.inv p (u q.2.1.1) - ZMod.inv p (u q.2.1.2.1))
            hk1 hk2 hk3
            (partner q.1 q.2.1.1) (partner q.1 q.2.1.2.1) (partner q.1 q.2.1.2.2)
            q.2.2.1 q.2.2.2.1 q.2.2.2.2 ht12 ht13 ht23)
      _ = I4.card * V.card := by simp
  have hI1_le : I1.card ≤ m ^ 4 := by
    calc I1.card ≤ (Finset.univ : Finset (Prod (Prod (Fin m) (Fin m)) (Prod (Fin m) (Fin m)))).card :=
          Finset.card_le_univ I1
      _ = m ^ 4 := by simp [pow_succ]; ring
  have hI3_le : I3.card ≤ m ^ 7 := by
    calc I3.card ≤ (Finset.univ : Finset (Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m)))))).card :=
          Finset.card_le_univ I3
      _ = m ^ 7 := by simp [ZMod.card, pow_succ]; ring
  have hI4_le : I4.card ≤ m ^ 7 := by
    calc I4.card ≤ (Finset.univ : Finset (Prod (ZMod m) (Prod (Prod (Fin m) (Prod (Fin m) (Fin m))) (Prod (Fin m) (Prod (Fin m) (Fin m)))))).card :=
          Finset.card_le_univ I4
      _ = m ^ 7 := by simp [ZMod.card, pow_succ]; ring
  have htot_lt : I1.card + I3.card + I4.card < p := by
    have hm4_lt : m ^ 4 < m ^ 7 := Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : 4 < 7)
    omega
  have hV_pos : 0 < V.card :=
    Finset.card_pos.mpr ⟨fun (e : Prod (Fin m) (Fin m)) => (0 : ZMod p),
      Finset.mem_univ (fun (e : Prod (Fin m) (Fin m)) => (0 : ZMod p))⟩
  have hBad_lt : Bad.card < V.card := by
    have hunion : Bad.card ≤ B1.card + (B3.card + B4.card) :=
      le_trans (Finset.card_union_le B1 (B3 ∪ B4)) (Nat.add_le_add_left (Finset.card_union_le B3 B4) B1.card)
    have hmul : p * Bad.card < p * V.card := by
      calc p * Bad.card
          ≤ p * (B1.card + (B3.card + B4.card)) := Nat.mul_le_mul_left p hunion
        _ = p * B1.card + p * B3.card + p * B4.card := by ring
        _ ≤ I1.card * V.card + I3.card * V.card + I4.card * V.card := by omega
        _ = (I1.card + I3.card + I4.card) * V.card := by ring
        _ < p * V.card := Nat.mul_lt_mul_of_pos_right htot_lt hV_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hne : (V \ Bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : V ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨zstar, hzstar⟩
  have hnot_bad : zstar ∉ Bad := (Finset.mem_sdiff.mp hzstar).2
  set z : Fin m → Fin m → ZMod p := fun (a : Fin m) (b : Fin m) => zstar (Prod.mk a b)
  -- Verify the three avoidance properties for z.
  have hprop1 : ∀ (s₁ r₁ s₂ r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ → (s₁ ≠ s₂ ∨ r₁ ≠ r₂) →
      patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂ := by
    intro s1 r1 s2 r2 hne1 hne2 hdiff heq
    set q := Prod.mk (Prod.mk s1 r1) (Prod.mk s2 r2)
    have hq : q ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne1, hne2, hdiff⟩
    have hker : zstar ∈ KerOf (c1 q) := by
      have hlin : Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m)))
          (fun (e : Prod (Fin m) (Fin m)) => c1 q e * zstar e) =
          patchHeight m p z s1 r1 - patchHeight m p z s2 r2 := by
        have hpt : ∀ (e : Prod (Fin m) (Fin m)), c1 q e * zstar e =
            patchBasis m p s1 r1 e * zstar e - patchBasis m p s2 r2 e * zstar e := by
          intro e; dsimp only [c1, q]; ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        rw [hprops.2.2.2 zstar s1 r1 hne1, hprops.2.2.2 zstar s2 r2 hne2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ zstar, by rw [hlin, heq, sub_self]⟩
    exact hnot_bad (Finset.mem_union_left (B3 ∪ B4) (Finset.mem_biUnion.mpr ⟨q, hq, hker⟩))
  have hprop2 : ∀ (h : ZMod m) (s₁ t₁ r₁ r₁' s₂ t₂ r₂ r₂' : Fin m),
      ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h →
      r₁ ≠ s₁ → r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ →
      ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) →
      ¬ ((s₁ = s₂ ∧ r₁ = r₂) ∧ (t₁ = t₂ ∧ r₁' = r₂')) →
      ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      patchHeight m p z s₁ r₁ + patchHeight m p z t₁ r₁' ≠
        patchHeight m p z s₂ r₂ + patchHeight m p z t₂ r₂' := by
    intro h s1 t1 r1 r1' s2 t2 r2 r2' hst1 hst2 hr1 hr1' hr2 hr2' hns1 hns2 hneq1 hneq2 heq
    have ht1 : t1 = partner h s1 := hpartner_eq h s1 t1 hst1
    have ht2 : t2 = partner h s2 := hpartner_eq h s2 t2 hst2
    subst ht1; subst ht2
    set q := Prod.mk h (Prod.mk (Prod.mk s1 (Prod.mk r1 r1')) (Prod.mk s2 (Prod.mk r2 r2')))
    have hq : q ∈ I3 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hr1, hr1', hr2, hr2', hns1, hns2, hneq1, hneq2⟩
    have hker : zstar ∈ KerOf (c3 q) := by
      have hlin : Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m)))
          (fun (e : Prod (Fin m) (Fin m)) => c3 q e * zstar e) =
          patchHeight m p z s1 r1 + patchHeight m p z (partner h s1) r1' -
          patchHeight m p z s2 r2 - patchHeight m p z (partner h s2) r2' := by
        have hpt : ∀ (e : Prod (Fin m) (Fin m)), c3 q e * zstar e =
            patchBasis m p s1 r1 e * zstar e + patchBasis m p (partner h s1) r1' e * zstar e -
            patchBasis m p s2 r2 e * zstar e - patchBasis m p (partner h s2) r2' e * zstar e := by
          intro e; dsimp only [c3, q]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hprops.2.2.2 zstar s1 r1 hr1.symm,
            hprops.2.2.2 zstar (partner h s1) r1' hr1'.symm,
            hprops.2.2.2 zstar s2 r2 hr2.symm,
            hprops.2.2.2 zstar (partner h s2) r2' hr2'.symm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ zstar, by rw [hlin]; linear_combination heq⟩
    exact hnot_bad (Finset.mem_union_right B1 (Finset.mem_union_left B4 (Finset.mem_biUnion.mpr ⟨q, hq, hker⟩)))
  have hprop3 : ∀ (h : ZMod m) (s₁ t₁ s₂ t₂ s₃ t₃ r₁ r₂ r₃ : Fin m),
      ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h →
      ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (t₀ + (Fin.val s₂ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ +
      (ZMod.inv p (t₀ + (Fin.val s₃ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ +
      (ZMod.inv p (t₀ + (Fin.val s₁ : ZMod p)) - ZMod.inv p (t₀ + (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p) := by
    intro h s1 t1 s2 t2 s3 t3 r1 r2 r3 hst1 hst2 hst3 hs12 hs13 hs23 hr1 hr2 hr3 heq
    have ht1 : t1 = partner h s1 := hpartner_eq h s1 t1 hst1
    have ht2 : t2 = partner h s2 := hpartner_eq h s2 t2 hst2
    have ht3 : t3 = partner h s3 := hpartner_eq h s3 t3 hst3
    subst ht1; subst ht2; subst ht3
    set q := Prod.mk h (Prod.mk (Prod.mk s1 (Prod.mk s2 s3)) (Prod.mk r1 (Prod.mk r2 r3)))
    have hq : q ∈ I4 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hs12, hs13, hs23, hr1, hr2, hr3⟩
    have hker : zstar ∈ KerOf (c4 q) := by
      have hlin : Finset.sum (Finset.univ : Finset (Prod (Fin m) (Fin m)))
          (fun (e : Prod (Fin m) (Fin m)) => c4 q e * zstar e) =
          (ZMod.inv p (u s2) - ZMod.inv p (u s3)) * patchHeight m p z (partner h s1) r1 +
          (ZMod.inv p (u s3) - ZMod.inv p (u s1)) * patchHeight m p z (partner h s2) r2 +
          (ZMod.inv p (u s1) - ZMod.inv p (u s2)) * patchHeight m p z (partner h s3) r3 := by
        have hpt : ∀ (e : Prod (Fin m) (Fin m)), c4 q e * zstar e =
            (ZMod.inv p (u s2) - ZMod.inv p (u s3)) * (patchBasis m p (partner h s1) r1 e * zstar e) +
            (ZMod.inv p (u s3) - ZMod.inv p (u s1)) * (patchBasis m p (partner h s2) r2 e * zstar e) +
            (ZMod.inv p (u s1) - ZMod.inv p (u s2)) * (patchBasis m p (partner h s3) r3 e * zstar e) := by
          intro e; dsimp only [c4, q]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hprops.2.2.2 zstar (partner h s1) r1 hr1.symm,
            hprops.2.2.2 zstar (partner h s2) r2 hr2.symm,
            hprops.2.2.2 zstar (partner h s3) r3 hr3.symm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ zstar, by rw [hlin]; exact heq⟩
    exact hnot_bad (Finset.mem_union_right B1 (Finset.mem_union_right B3 (Finset.mem_biUnion.mpr ⟨q, hq, hker⟩)))
  exact ⟨z, hprop1, hprop2, hprop3⟩

end Erdos66
