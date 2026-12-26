module

public import Erdos66.Digits.Cyclic
public import Erdos66.Digits.MixedRadix

/-! # Buffer digits and the 48-coordinate block -/

@[expose] public section

namespace Erdos66

/-- For a multi-indexed class family S on ((ZMod (p + 1))²)^k, sums the ordered representation
counts of w from S(σ) × S(τ) over all index pairs (σ, τ) satisfying σ_i + τ_i ≡ h_i (mod m_i) in
every coordinate. -/
noncomputable def vecClassRepSum :
    ∀ (k : ℕ), ∀ (p : ℕ), ∀ (m : Fin k → ℕ), ((∀ (i : Fin k), Fin (m i)) → Set (Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1)))) → (Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1))) →
      (∀ (i : Fin k), ZMod (m i)) → ℕ :=
  fun (k : ℕ) (p : ℕ) (m : Fin k → ℕ) (S : (∀ (i : Fin k), Fin (m i)) → Set (Fin k →
    Prod (ZMod (p + 1)) (ZMod (p + 1)))) (w : Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1))) (h : ∀
    (i : Fin k), ZMod (m i)) => Finset.sum (Finset.filter (fun (στ : Prod (∀ (i : Fin k),
    Fin (m i)) (∀ (i : Fin k), Fin (m i))) => ∀ (i : Fin k),
    ((Fin.val (Prod.fst στ i) + Fin.val (Prod.snd στ i) : ℕ) : ZMod (m i)) =
    h i) (Finset.univ : Finset (Prod (∀ (i : Fin k), Fin (m i)) (∀ (i : Fin k),
    Fin (m i))))) (fun (στ : Prod (∀ (i : Fin k), Fin (m i)) (∀ (i : Fin k), Fin (m i))) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1))) (Fin k →
    Prod (ZMod (p + 1)) (ZMod (p + 1)))) => Prod.fst r ∈ S (Prod.fst στ) ∧
    Prod.snd r ∈ S (Prod.snd στ) ∧ Prod.fst r + Prod.snd r = w)))

/-- For an m-class family F on (ZMod (p + 1))², sums the ordered representation counts of w from F_s
× F_t over all pairs (s, t) with s + t ≡ h (mod m). -/
noncomputable def planeClassRepSum :
    ∀ (p : ℕ), ∀ (m : ℕ), (Fin m → Set (Prod (ZMod (p + 1)) (ZMod (p + 1)))) →
      Prod (ZMod (p + 1)) (ZMod (p + 1)) → ZMod m → ℕ :=
  fun (p : ℕ) (m : ℕ) (F : Fin m → Set (Prod (ZMod (p + 1)) (ZMod (p + 1)))) (w : Prod (ZMod (p + 1))
    (ZMod (p + 1))) (h : ZMod m) => Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
    ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
    h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod (p + 1)) (ZMod (p + 1))) (Prod (ZMod (p + 1)) (ZMod
    (p + 1)))) => Prod.fst r ∈ F (Prod.fst st) ∧ Prod.snd r ∈ F (Prod.snd st) ∧
    Prod.fst r + Prod.snd r = w)))

/-- When two sets T₁, T₂ ⊆ ((ZMod (p + 1))²)^{n + 1} are defined by prefix membership and a
last-coordinate prefix-dependent translation g_n, the number of ordered representations of w from T₁
× T₂ equals the sum over prefix representation pairs (x', y') of the representation counts of w_n -
g_n(x') - g_n(y') from the last-coordinate fibers. -/
theorem prefixTwisted_step_rep_split :
    ∀ (n : ℕ), ∀ (p : ℕ), ∀ (T_pref1 : Set (Fin n → Prod (ZMod (p + 1)) (ZMod (p + 1)))),
      ∀ (T_pref2 : Set (Fin n → Prod (ZMod (p + 1)) (ZMod (p + 1)))),
      ∀ (F_last1 : Set (Prod (ZMod (p + 1)) (ZMod (p + 1)))),
      ∀ (F_last2 : Set (Prod (ZMod (p + 1)) (ZMod (p + 1)))), ∀ (g_n : (Fin n →
      Prod (ZMod (p + 1)) (ZMod (p + 1))) → Prod (ZMod (p + 1)) (ZMod (p + 1))),
      ∀ (T1 : Set (Fin (n + 1) → Prod (ZMod (p + 1)) (ZMod (p + 1)))), ∀ (T2 : Set (Fin (n + 1) →
      Prod (ZMod (p + 1)) (ZMod (p + 1)))), (∀ (x : Fin (n + 1) →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), x ∈ T1 ↔ Fin.init x ∈ T_pref1 ∧
      x (Fin.last n) - g_n (Fin.init x) ∈ F_last1) → (∀ (y : Fin (n + 1) →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), y ∈ T2 ↔ Fin.init y ∈ T_pref2 ∧
      y (Fin.last n) - g_n (Fin.init y) ∈ F_last2) → ∀ (w : Fin (n + 1) →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), ∀ (Pref : Finset (Prod (Fin n →
      Prod (ZMod (p + 1)) (ZMod (p + 1))) (Fin n → Prod (ZMod (p + 1)) (ZMod (p + 1))))),
      (∀ (xy : Prod (Fin n → Prod (ZMod (p + 1)) (ZMod (p + 1))) (Fin n →
      Prod (ZMod (p + 1)) (ZMod (p + 1)))), xy ∈ Pref ↔ Prod.fst xy ∈ T_pref1 ∧ Prod.snd xy ∈ T_pref2 ∧
      Prod.fst xy + Prod.snd xy = Fin.init w) → Set.ncard (Set.ofPred (fun (r : Prod (Fin (n + 1) →
      Prod (ZMod (p + 1)) (ZMod (p + 1))) (Fin (n + 1) → Prod (ZMod (p + 1)) (ZMod (p + 1)))) =>
      Prod.fst r ∈ T1 ∧ Prod.snd r ∈ T2 ∧ Prod.fst r + Prod.snd r = w)) =
      Finset.sum Pref (fun (xy : Prod (Fin n → Prod (ZMod (p + 1)) (ZMod (p + 1))) (Fin n →
      Prod (ZMod (p + 1)) (ZMod (p + 1)))) => Set.ncard (Set.ofPred (fun (uv : Prod (Prod (ZMod (p + 1))
      (ZMod (p + 1))) (Prod (ZMod (p + 1)) (ZMod (p + 1)))) => Prod.fst uv ∈ F_last1 ∧
      Prod.snd uv ∈ F_last2 ∧ Prod.fst uv + Prod.snd uv =
      w (Fin.last n) - g_n (Prod.fst xy) - g_n (Prod.snd xy)))) := by
  intro n p T_pref1 T_pref2 F_last1 F_last2 g_n T1 T2 hT1 hT2 w Pref hPref
  classical
  let Pt := ZMod (p + 1) × ZMod (p + 1)
  have hsi : ∀ (x' : Fin n → Pt) (a : Pt), Fin.init (Fin.snoc x' a : Fin (n + 1) → Pt) = x' := fun x' a =>
    funext (fun i => by rw [Fin.init_def]; simp only [Fin.snoc_castSucc])
  set Sf : Set ((Fin (n + 1) → Pt) × (Fin (n + 1) → Pt)) := Set.ofPred (fun r => r.1 ∈ T1 ∧ r.2 ∈ T2 ∧ r.1 + r.2 = w)
  have hSf : Sf.Finite := Set.toFinite Sf
  rw [Set.ncard_eq_toFinset_card Sf hSf]
  let Fib : (Fin n → Pt) × (Fin n → Pt) → Finset (Pt × Pt) := fun xy =>
    Finset.univ.filter (fun uv => uv.1 ∈ F_last1 ∧ uv.2 ∈ F_last2 ∧ uv.1 + uv.2 = w (Fin.last n) - g_n xy.1 - g_n xy.2)
  have hFc : ∀ xy, (Fib xy).card = Set.ncard (Set.ofPred (fun uv : Pt × Pt => uv.1 ∈ F_last1 ∧ uv.2 ∈ F_last2 ∧ uv.1 + uv.2 = w (Fin.last n) - g_n xy.1 - g_n xy.2)) := fun xy => by
    let Sxy : Set (Pt × Pt) := Set.ofPred (fun uv : Pt × Pt => uv.1 ∈ F_last1 ∧ uv.2 ∈ F_last2 ∧ uv.1 + uv.2 = w (Fin.last n) - g_n xy.1 - g_n xy.2)
    rw [Set.ncard_eq_toFinset_card Sxy (Set.toFinite Sxy)]; congr 1; ext uv; simp [Fib, Sxy]
  rw [Finset.sum_congr rfl (fun xy hxy => (hFc xy).symm), ← Finset.card_sigma]
  apply Finset.card_bij (fun r hr =>
    (⟨(Fin.init r.1, Fin.init r.2), (r.1 (Fin.last n) - g_n (Fin.init r.1), r.2 (Fin.last n) - g_n (Fin.init r.2))⟩ :
      Sigma (fun xy : (Fin n → Pt) × (Fin n → Pt) => Pt × Pt)))
  · intro r hr
    have hr1 := (Set.Finite.mem_toFinset hSf).mp hr
    have hx := (hT1 r.1).mp hr1.1; have hy := (hT2 r.2).mp hr1.2.1
    have hadd_l : r.1 (Fin.last n) + r.2 (Fin.last n) = w (Fin.last n) := congrFun hr1.2.2 (Fin.last n)
    rw [Finset.mem_sigma]
    exact ⟨(hPref (Fin.init r.1, Fin.init r.2)).mpr ⟨hx.1, hy.1, funext (fun i => congrFun hr1.2.2 (Fin.castSucc i))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ (r.1 (Fin.last n) - g_n (Fin.init r.1), r.2 (Fin.last n) - g_n (Fin.init r.2)),
        hx.2, hy.2, by rw [← hadd_l]; ring⟩⟩
  · intro r1 h1 r2 h2 heq
    have hfst : (Fin.init r1.1, Fin.init r1.2) = (Fin.init r2.1, Fin.init r2.2) := congrArg Sigma.fst heq
    have hsnd : (r1.1 (Fin.last n) - g_n (Fin.init r1.1), r1.2 (Fin.last n) - g_n (Fin.init r1.2)) =
        (r2.1 (Fin.last n) - g_n (Fin.init r2.1), r2.2 (Fin.last n) - g_n (Fin.init r2.2)) := by simpa using congrArg Sigma.snd heq
    have hi1 : Fin.init r1.1 = Fin.init r2.1 := congrArg Prod.fst hfst
    have hi2 : Fin.init r1.2 = Fin.init r2.2 := congrArg Prod.snd hfst
    have hl1 : r1.1 (Fin.last n) = r2.1 (Fin.last n) := by have h := congrArg Prod.fst hsnd; rw [hi1] at h; exact sub_left_inj.mp h
    have hl2 : r1.2 (Fin.last n) = r2.2 (Fin.last n) := by have h := congrArg Prod.snd hsnd; rw [hi2] at h; exact sub_left_inj.mp h
    exact Prod.ext (funext (Fin.lastCases hl1 (fun i' => congrFun hi1 i'))) (funext (Fin.lastCases hl2 (fun i' => congrFun hi2 i')))
  · intro z hz; rcases z with ⟨⟨x', y'⟩, ⟨u, v⟩⟩; rw [Finset.mem_sigma] at hz
    have hxy := (hPref (x', y')).mp hz.1; dsimp only [Fib] at hz; have huv := (Finset.mem_filter.mp hz.2).2
    let x : Fin (n + 1) → Pt := Fin.snoc x' (u + g_n x')
    let y : Fin (n + 1) → Pt := Fin.snoc y' (v + g_n y')
    have hxT : x ∈ T1 := (hT1 x).mpr (by simp only [x, hsi, Fin.snoc_last, add_sub_cancel_right]; exact ⟨hxy.1, huv.1⟩)
    have hyT : y ∈ T2 := (hT2 y).mpr (by simp only [y, hsi, Fin.snoc_last, add_sub_cancel_right]; exact ⟨hxy.2.1, huv.2.1⟩)
    have hlast_xy : (x + y) (Fin.last n) = w (Fin.last n) := by
      simp only [Pi.add_apply, x, y, Fin.snoc_last]
      calc (u + g_n x') + (v + g_n y') = (u + v) + g_n x' + g_n y' := by ring
        _ = (w (Fin.last n) - g_n x' - g_n y') + g_n x' + g_n y' := by rw [huv.2.2]
        _ = w (Fin.last n) := by ring
    have hxyw : x + y = w := funext (Fin.lastCases hlast_xy
      (fun i' => by simp only [Pi.add_apply, x, y, Fin.snoc_castSucc]; exact congrFun hxy.2.2 i'))
    exact ⟨(x, y), (Set.Finite.mem_toFinset hSf).mpr ⟨hxT, hyT, hxyw⟩,
      Sigma.ext (Prod.ext (hsi x' (u + g_n x')) (hsi y' (v + g_n y')))
        (heq_of_eq (by simp only [x, y, hsi, Fin.snoc_last, add_sub_cancel_right]))⟩

/-- For any k planes with pairwise-disjoint classes F_{i, s} ⊆ (ZMod (p + 1))² having modular sumset
flatness in [L_i, U_{b, i}] and any strictly prefix-dependent translations f_tr, the
prefix-translated classes T(σ) preserve exact product cardinalities ∏_i |F_{i, σ_i}|, pairwise
disjointness, and modular sumset flatness in [∏_i L_i, ∏_i U_{b, i}]. -/
theorem prefixTwisted_untwisted_props :
    ∀ (k : ℕ), ∀ (p : ℕ), ∀ (m : Fin k → ℕ), (∀ (i : Fin k), 1 ≤ m i) →
      ∀ (F : ∀ (i : Fin k), Fin (m i) → Set (Prod (ZMod (p + 1)) (ZMod (p + 1)))), (∀ (i : Fin k),
      ∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → ∀ (q : Prod (ZMod (p + 1)) (ZMod (p + 1))),
      ¬ (q ∈ F i s ∧ q ∈ F i s')) → ∀ (L : Fin k → ℝ), ∀ (U_b : Fin k →
      ℝ), (∀ (i : Fin k), (0 : ℝ) ≤ L i ∧ (∀ (a : ZMod (p + 1)), ∀ (b₀ : ZMod (p + 1)),
      ∀ (h : ZMod (m i)), L i ≤ (planeClassRepSum p (m i) (F i) (Prod.mk a b₀) h : ℝ) ∧
      (planeClassRepSum p (m i) (F i) (Prod.mk a b₀) h : ℝ) ≤ U_b i)) → ∀ (f_tr : Fin k → (Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))) → Prod (ZMod (p + 1)) (ZMod (p + 1))), (∀ (i : Fin k),
      ∀ (x : Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1))), ∀ (y : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), (∀ (j : Fin k), Fin.val j < Fin.val i → x j = y j) →
      f_tr i x = f_tr i y) → ∀ (T : (∀ (i : Fin k), Fin (m i)) → Set (Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1)))), (∀ (σ : ∀ (i : Fin k), Fin (m i)), ∀ (x : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), x ∈ T σ ↔ ∀ (i : Fin k), x i - f_tr i x ∈ F i (σ i)) →
      (∀ (σ : ∀ (i : Fin k), Fin (m i)), Set.ncard (T σ) =
      Finset.prod (Finset.univ : Finset (Fin k)) (fun (i : Fin k) => Set.ncard (F i (σ i)))) ∧
      (∀ (σ : ∀ (i : Fin k), Fin (m i)), ∀ (τ : ∀ (i : Fin k), Fin (m i)), σ ≠ τ → ∀ (x : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), ¬ (x ∈ T σ ∧ x ∈ T τ)) ∧ (∀ (w : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), ∀ (h : ∀ (i : Fin k), ZMod (m i)),
      Finset.prod (Finset.univ : Finset (Fin k)) L ≤ (vecClassRepSum k p m T w h : ℝ) ∧
      (vecClassRepSum k p m T w h : ℝ) ≤ Finset.prod (Finset.univ : Finset (Fin k)) U_b) := by
  intro k; classical
  induction k with
  | zero =>
    intro p m hm F hF_disj L U_b hF_flat f_tr hf_tr T hT
    have hcard : ∀ σ, Set.ncard (T σ) = Finset.univ.prod (fun i : Fin 0 => Set.ncard (F i (σ i))) := fun σ => by
      have hu : T σ = Set.univ := by ext x; simp only [Set.mem_univ, iff_true, hT σ x]; exact fun i => Fin.elim0 i
      rw [hu, Set.ncard_univ, Finset.prod_eq_one (fun i hi => Fin.elim0 i)]; simp
    have hdisj : ∀ σ τ, σ ≠ τ → ∀ x, ¬ (x ∈ T σ ∧ x ∈ T τ) := fun σ τ hne => False.elim (hne (funext (fun i => Fin.elim0 i)))
    have hflat : ∀ w h, Finset.univ.prod L ≤ (vecClassRepSum 0 p m T w h : ℝ) ∧ (vecClassRepSum 0 p m T w h : ℝ) ≤ Finset.univ.prod U_b := by
      intro w h; simp only [Finset.univ_eq_empty, Finset.prod_empty, vecClassRepSum]
      have hf : (Finset.univ : Finset ((∀ i : Fin 0, Fin (m i)) × (∀ i : Fin 0, Fin (m i)))).filter
          (fun στ => ∀ i : Fin 0, (((στ.1 i).val + (στ.2 i).val : ℕ) : ZMod (m i)) = h i) = Finset.univ := by
        ext στ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact fun i => Fin.elim0 i
      have hc1 : ∀ στ : (∀ i : Fin 0, Fin (m i)) × (∀ i : Fin 0, Fin (m i)),
          Set.ncard (Set.ofPred (fun r : (Fin 0 → ZMod (p + 1) × ZMod (p + 1)) × (Fin 0 → ZMod (p + 1) × ZMod (p + 1)) => r.1 ∈ T στ.1 ∧ r.2 ∈ T στ.2 ∧ r.1 + r.2 = w)) = 1 := fun στ => by
        have hu : Set.ofPred (fun r : (Fin 0 → ZMod (p + 1) × ZMod (p + 1)) × (Fin 0 → ZMod (p + 1) × ZMod (p + 1)) => r.1 ∈ T στ.1 ∧ r.2 ∈ T στ.2 ∧ r.1 + r.2 = w) = Set.univ := by
          ext r; simp only [Set.mem_univ, iff_true]
          exact ⟨(hT στ.1 r.1).mpr (fun i => Fin.elim0 i), (hT στ.2 r.2).mpr (fun i => Fin.elim0 i), funext (fun i => Fin.elim0 i)⟩
        rw [hu, Set.ncard_univ]; simp
      rw [hf, Finset.sum_congr rfl (fun στ hστ => hc1 στ), Finset.sum_const, smul_eq_mul, mul_one]
      have hcu : (Finset.univ : Finset ((∀ i : Fin 0, Fin (m i)) × (∀ i : Fin 0, Fin (m i)))).card = 1 := by simp
      rw [hcu, Nat.cast_one]; exact ⟨le_refl 1, le_refl 1⟩
    exact ⟨hcard, hdisj, hflat⟩
  | succ n ih =>
    intro p m hm F hF_disj L U_b hF_flat f_tr hf_tr T hT
    let Pt := ZMod (p + 1) × ZMod (p + 1)
    let m' : Fin n → ℕ := fun i => m (Fin.castSucc i)
    let F' : ∀ i : Fin n, Fin (m' i) → Set Pt := fun i => F (Fin.castSucc i)
    let L' := fun i : Fin n => L (Fin.castSucc i); let U_b' := fun i : Fin n => U_b (Fin.castSucc i)
    let f_tr' : Fin n → (Fin n → Pt) → Pt := fun i x' => f_tr (Fin.castSucc i) (Fin.snoc x' 0)
    let g_n : (Fin n → Pt) → Pt := fun x' => f_tr (Fin.last n) (Fin.snoc x' 0)
    let T' : (∀ i : Fin n, Fin (m' i)) → Set (Fin n → Pt) := fun σ' => Set.ofPred (fun x' => ∀ i, x' i - f_tr' i x' ∈ F' i (σ' i))
    have hIH := ih p m' (fun i => hm (Fin.castSucc i)) F' (fun i => hF_disj (Fin.castSucc i)) L' U_b' (fun i => hF_flat (Fin.castSucc i))
      f_tr' (fun i x' y' hxy => hf_tr (Fin.castSucc i) (Fin.snoc x' 0) (Fin.snoc y' 0) (fun j hj => by
        have hjlt : j.val < n := lt_trans hj i.isLt
        rw [show j = Fin.castSucc ⟨j.val, hjlt⟩ from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hxy ⟨j.val, hjlt⟩ hj))
      T' (fun σ' x' => Iff.rfl)
    have hf_cast : ∀ (i : Fin n) (x : Fin (n + 1) → Pt), f_tr (Fin.castSucc i) x = f_tr' i (Fin.init x) := fun i x =>
      hf_tr (Fin.castSucc i) x (Fin.snoc (Fin.init x) 0) (fun j hj => by
        have hjlt : j.val < n := lt_trans hj i.isLt
        rw [show j = Fin.castSucc ⟨j.val, hjlt⟩ from Fin.ext rfl, Fin.snoc_castSucc, Fin.init_def])
    have hf_last : ∀ x : Fin (n + 1) → Pt, f_tr (Fin.last n) x = g_n (Fin.init x) := fun x =>
      hf_tr (Fin.last n) x (Fin.snoc (Fin.init x) 0) (fun j hj => by
        rw [show j = Fin.castSucc ⟨j.val, hj⟩ from Fin.ext rfl, Fin.snoc_castSucc, Fin.init_def])
    have hT_split : ∀ σ x, x ∈ T σ ↔ Fin.init x ∈ T' (fun i => σ (Fin.castSucc i)) ∧ x (Fin.last n) - g_n (Fin.init x) ∈ F (Fin.last n) (σ (Fin.last n)) := by
      intro σ x; rw [hT σ x]
      exact ⟨fun hx => ⟨fun i => by rw [← hf_cast i x]; exact hx (Fin.castSucc i), by rw [← hf_last x]; exact hx (Fin.last n)⟩,
        fun ⟨h1, h2⟩ => Fin.lastCases (by rw [hf_last x]; exact h2) (fun i' => by rw [hf_cast i' x]; exact h1 i')⟩
    have hsi : ∀ (x' : Fin n → Pt) (a : Pt), Fin.init (Fin.snoc x' a : Fin (n + 1) → Pt) = x' := fun x' a =>
      funext (fun i => by rw [Fin.init_def]; simp only [Fin.snoc_castSucc])
    have hcard : ∀ σ, Set.ncard (T σ) = Finset.univ.prod (fun i : Fin (n + 1) => Set.ncard (F i (σ i))) := by
      intro σ; rw [Fin.prod_univ_castSucc, ← hIH.1 (fun i => σ (Fin.castSucc i))]
      have h1 := Set.toFinite (T σ); have h2 := Set.toFinite (T' (fun i => σ (Fin.castSucc i))); have h3 := Set.toFinite (F (Fin.last n) (σ (Fin.last n)))
      rw [Set.ncard_eq_toFinset_card (T σ) h1, Set.ncard_eq_toFinset_card (T' (fun i => σ (Fin.castSucc i))) h2,
        Set.ncard_eq_toFinset_card (F (Fin.last n) (σ (Fin.last n))) h3, ← Finset.card_product]
      apply Finset.card_bij (fun x hx => (Fin.init x, x (Fin.last n) - g_n (Fin.init x)))
      · intro x hx; have hm := (hT_split σ x).mp ((Set.Finite.mem_toFinset h1).mp hx)
        exact Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset h2).mpr hm.1, (Set.Finite.mem_toFinset h3).mpr hm.2⟩
      · intro x1 hx1 x2 hx2 heq
        have hi : Fin.init x1 = Fin.init x2 := congrArg Prod.fst heq
        have hls : x1 (Fin.last n) - g_n (Fin.init x1) = x2 (Fin.last n) - g_n (Fin.init x2) := congrArg Prod.snd heq
        rw [hi] at hls
        exact funext (Fin.lastCases (sub_left_inj.mp hls) (fun i' => congrFun hi i'))
      · intro xu hxu; rcases xu with ⟨x', u⟩
        have hx' := (Set.Finite.mem_toFinset h2).mp (Finset.mem_product.mp hxu).1
        have hu := (Set.Finite.mem_toFinset h3).mp (Finset.mem_product.mp hxu).2
        let x : Fin (n + 1) → Pt := Fin.snoc x' (u + g_n x')
        exact ⟨x, (Set.Finite.mem_toFinset h1).mpr ((hT_split σ x).mpr (by simp only [x, hsi, Fin.snoc_last, add_sub_cancel_right]; exact ⟨hx', hu⟩)),
          by simp only [x, hsi, Fin.snoc_last, add_sub_cancel_right]⟩
    have hdisj : ∀ σ τ, σ ≠ τ → ∀ x, ¬ (x ∈ T σ ∧ x ∈ T τ) := fun σ τ hne x ⟨h1, h2⟩ => by
      have s1 := (hT_split σ x).mp h1; have s2 := (hT_split τ x).mp h2
      have hi : (fun i => σ (Fin.castSucc i)) = (fun i => τ (Fin.castSucc i)) := by
        by_contra h; exact hIH.2.1 (fun i => σ (Fin.castSucc i)) (fun i => τ (Fin.castSucc i)) h (Fin.init x) ⟨s1.1, s2.1⟩
      have hl : σ (Fin.last n) = τ (Fin.last n) := by
        by_contra h; exact hF_disj (Fin.last n) (σ (Fin.last n)) (τ (Fin.last n)) h (x (Fin.last n) - g_n (Fin.init x)) ⟨s1.2, s2.2⟩
      exact hne (funext (Fin.lastCases hl (fun i' => congrFun hi i')))
    have hflat : ∀ w h, Finset.univ.prod L ≤ (vecClassRepSum (n + 1) p m T w h : ℝ) ∧ (vecClassRepSum (n + 1) p m T w h : ℝ) ≤ Finset.univ.prod U_b := by
      intro w h
      let Idx := ∀ i : Fin (n + 1), Fin (m i); let Idx' := ∀ i : Fin n, Fin (m' i)
      let w' := Fin.init w; let wn := w (Fin.last n); let h' := fun i : Fin n => h (Fin.castSucc i); let hn := h (Fin.last n)
      let FAll : Finset (Idx × Idx) := Finset.univ.filter (fun στ => ∀ i, (((στ.1 i).val + (στ.2 i).val : ℕ) : ZMod (m i)) = h i)
      let FPref : Finset (Idx' × Idx') := Finset.univ.filter (fun στ' => ∀ i, (((στ'.1 i).val + (στ'.2 i).val : ℕ) : ZMod (m' i)) = h' i)
      let FLast : Finset (Fin (m (Fin.last n)) × Fin (m (Fin.last n))) := Finset.univ.filter (fun st => ((st.1.val + st.2.val : ℕ) : ZMod (m (Fin.last n))) = hn)
      let PP : Idx' → Idx' → Finset ((Fin n → Pt) × (Fin n → Pt)) := fun σ' τ' =>
        Finset.univ.filter (fun xy => xy.1 ∈ T' σ' ∧ xy.2 ∈ T' τ' ∧ xy.1 + xy.2 = w')
      have hPP_c : ∀ σ' τ', (PP σ' τ').card = Set.ncard (Set.ofPred (fun r : (Fin n → Pt) × (Fin n → Pt) => r.1 ∈ T' σ' ∧ r.2 ∈ T' τ' ∧ r.1 + r.2 = w')) := fun σ' τ' => by
        let Sp : Set ((Fin n → Pt) × (Fin n → Pt)) := Set.ofPred (fun r => r.1 ∈ T' σ' ∧ r.2 ∈ T' τ' ∧ r.1 + r.2 = w')
        rw [Set.ncard_eq_toFinset_card Sp (Set.toFinite Sp)]; congr 1; ext r; simp [PP, Sp]
      have hsplit : vecClassRepSum (n + 1) p m T w h =
          FPref.sum (fun στ' => (PP στ'.1 στ'.2).sum (fun xy => planeClassRepSum p (m (Fin.last n)) (F (Fin.last n)) (wn - g_n xy.1 - g_n xy.2) hn)) := by
        dsimp only [vecClassRepSum, planeClassRepSum]
        have hbij : FAll.sum (fun στ => Set.ncard (Set.ofPred (fun r : (Fin (n + 1) → Pt) × (Fin (n + 1) → Pt) => r.1 ∈ T στ.1 ∧ r.2 ∈ T στ.2 ∧ r.1 + r.2 = w))) =
            (FPref ×ˢ FLast).sum (fun p' => (PP p'.1.1 p'.1.2).sum (fun xy =>
              Set.ncard (Set.ofPred (fun uv : Pt × Pt => uv.1 ∈ F (Fin.last n) p'.2.1 ∧ uv.2 ∈ F (Fin.last n) p'.2.2 ∧ uv.1 + uv.2 = wn - g_n xy.1 - g_n xy.2)))) := by
          apply Finset.sum_bij (fun στ hστ => ((fun i => στ.1 (Fin.castSucc i), fun i => στ.2 (Fin.castSucc i)), (στ.1 (Fin.last n), στ.2 (Fin.last n))))
          · intro στ hστ; have h1 := (Finset.mem_filter.mp hστ).2
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (fun i => στ.1 (Fin.castSucc i), fun i => στ.2 (Fin.castSucc i)), fun i => h1 (Fin.castSucc i)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ (στ.1 (Fin.last n), στ.2 (Fin.last n)), h1 (Fin.last n)⟩⟩
          · intro a ha b hb heq
            have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            exact Prod.ext (funext (Fin.lastCases (congrArg Prod.fst h2) (fun i => congrFun (congrArg Prod.fst h1) i)))
              (funext (Fin.lastCases (congrArg Prod.snd h2) (fun i => congrFun (congrArg Prod.snd h1) i)))
          · intro p' hp'; rcases p' with ⟨⟨σ', τ'⟩, ⟨s, t⟩⟩
            have hpr := Finset.mem_product.mp hp'
            have h1 := (Finset.mem_filter.mp hpr.1).2; have h2 := (Finset.mem_filter.mp hpr.2).2
            let σ : Idx := Fin.snoc (α := fun i => Fin (m i)) σ' s
            let τ : Idx := Fin.snoc (α := fun i => Fin (m i)) τ' t
            exact ⟨(σ, τ), Finset.mem_filter.mpr ⟨Finset.mem_univ (σ, τ), Fin.lastCases (by simp only [σ, τ, Fin.snoc_last]; exact h2) (fun i' => by simp only [σ, τ, Fin.snoc_castSucc]; exact h1 i')⟩,
              Prod.ext (Prod.ext (funext (fun i => by simp only [σ, Fin.snoc_castSucc])) (funext (fun i => by simp only [τ, Fin.snoc_castSucc])))
                (Prod.ext (by simp only [σ, Fin.snoc_last]) (by simp only [τ, Fin.snoc_last]))⟩
          · intro στ hστ
            exact prefixTwisted_step_rep_split n p (T' (fun i => στ.1 (Fin.castSucc i))) (T' (fun i => στ.2 (Fin.castSucc i)))
              (F (Fin.last n) (στ.1 (Fin.last n))) (F (Fin.last n) (στ.2 (Fin.last n))) g_n (T στ.1) (T στ.2) (hT_split στ.1) (hT_split στ.2) w
              (PP (fun i => στ.1 (Fin.castSucc i)) (fun i => στ.2 (Fin.castSucc i))) (fun xy => by simp only [PP, Finset.mem_filter, Finset.mem_univ, true_and, w'])
        rw [hbij, Finset.sum_product]
        exact Finset.sum_congr rfl (fun στ' hστ' => by dsimp only; exact Finset.sum_comm)
      rw [hsplit, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hIHb := hIH.2.2 w' h'
      have hLnn : (0 : ℝ) ≤ L (Fin.last n) := (hF_flat (Fin.last n)).1
      have hUnn : (0 : ℝ) ≤ U_b (Fin.last n) := by have h0 := (hF_flat (Fin.last n)).2 0 0 hn; linarith
      have hIn : ∀ xy : (Fin n → Pt) × (Fin n → Pt), L (Fin.last n) ≤ (planeClassRepSum p (m (Fin.last n)) (F (Fin.last n)) (wn - g_n xy.1 - g_n xy.2) hn : ℝ) ∧
          (planeClassRepSum p (m (Fin.last n)) (F (Fin.last n)) (wn - g_n xy.1 - g_n xy.2) hn : ℝ) ≤ U_b (Fin.last n) := fun xy => by
        simpa only [Prod.mk.eta] using (hF_flat (Fin.last n)).2 (wn - g_n xy.1 - g_n xy.2).1 (wn - g_n xy.1 - g_n xy.2).2 hn
      have hPrefEq : FPref.sum (fun στ' => (PP στ'.1 στ'.2).card) = vecClassRepSum n p m' T' w' h' :=
        Finset.sum_congr rfl (fun στ' hστ' => hPP_c στ'.1 στ'.2)
      constructor
      · calc Finset.univ.prod L' * L (Fin.last n)
            ≤ ((FPref.sum (fun στ' => (PP στ'.1 στ'.2).card) : ℕ) : ℝ) * L (Fin.last n) := by rw [hPrefEq]; exact mul_le_mul_of_nonneg_right hIHb.1 hLnn
          _ = FPref.sum (fun στ' => (PP στ'.1 στ'.2).sum (fun xy => L (Fin.last n))) := by
              rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun στ' hστ' => by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ ((FPref.sum (fun στ' => (PP στ'.1 στ'.2).sum (fun xy => planeClassRepSum p (m (Fin.last n)) (F (Fin.last n)) (wn - g_n xy.1 - g_n xy.2) hn)) : ℕ) : ℝ) := by
              rw [Nat.cast_sum]; exact Finset.sum_le_sum (fun στ' hστ' => by rw [Nat.cast_sum]; exact Finset.sum_le_sum (fun xy hxy => (hIn xy).1))
      · calc ((FPref.sum (fun στ' => (PP στ'.1 στ'.2).sum (fun xy => planeClassRepSum p (m (Fin.last n)) (F (Fin.last n)) (wn - g_n xy.1 - g_n xy.2) hn)) : ℕ) : ℝ)
            ≤ FPref.sum (fun στ' => (PP στ'.1 στ'.2).sum (fun xy => U_b (Fin.last n))) := by
              rw [Nat.cast_sum]; exact Finset.sum_le_sum (fun στ' hστ' => by rw [Nat.cast_sum]; exact Finset.sum_le_sum (fun xy hxy => (hIn xy).2))
          _ = ((FPref.sum (fun στ' => (PP στ'.1 στ'.2).card) : ℕ) : ℝ) * U_b (Fin.last n) := by
              rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun στ' hστ' => by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ Finset.univ.prod U_b' * U_b (Fin.last n) := by rw [hPrefEq]; exact mul_le_mul_of_nonneg_right hIHb.2 hUnn
    exact ⟨hcard, hdisj, hflat⟩

/-- For heterogeneous base moduli B_i = B_pred i + 1 ≥ 2 and filler f ≥ 2 (radices R_i = B_i * f and
modulus q = ∏_{i < k} R_i), proves: (1) single-sided non-boundary carry uniqueness (equal filler
digits of a and a' avoiding the target filler digits of v force identical full carry sequences and
identical top carry); and (2) the heterogeneous filler-buffered cyclic pair convolution upper bound
≤ (f + 1)^k * U_mod for any pair weight W on the product of residue groups with uniform modular
convolution bound U_mod. -/
theorem mixedRadix_filler_smoothing_upper :
    ∀ (k : ℕ), ∀ (B_pred : ℕ → ℕ), (∀ (i : ℕ), i < k → 1 ≤ B_pred i) → ∀ (f : ℕ), 2 ≤ f → ∀ (R : ℕ →
      ℕ), (∀ (i : ℕ), R i = (B_pred i + 1) * f) → ∀ (q : ℕ), q = mixedRadixPlace R k →
      (∀ (a : ℕ), a < q → ∀ (b : ℕ), b < q → ∀ (a' : ℕ), a' < q → ∀ (b' : ℕ), b' < q →
      ∀ (v : ℕ), v < q → ∀ (c_top : ℕ), c_top ≤ 1 → ∀ (c_top' : ℕ), c_top' ≤ 1 → a + b = v + c_top * q →
      a' + b' = v + c_top' * q → (∀ (i : Fin k), ((a / mixedRadixPlace R (Fin.val i)) % R (Fin.val i)) /
      (B_pred (Fin.val i) + 1) = ((a' / mixedRadixPlace R (Fin.val i)) % R (Fin.val i)) / (B_pred
      (Fin.val i) + 1)) → (∀ (i : Fin k), ((a / mixedRadixPlace R (Fin.val i)) % R (Fin.val i)) /
      (B_pred (Fin.val i) + 1) ≠ ((v / mixedRadixPlace R (Fin.val i)) % R (Fin.val i)) / (B_pred
      (Fin.val i) + 1)) → c_top = c_top' ∧ (∀ (η : Fin (k + 1) → ℕ), ∀ (η' : Fin (k + 1) →
      ℕ), η (0 : Fin (k + 1)) = 0 → (∀ (r : Fin k), η (Fin.succ r) ≤ 1 ∧
      (a / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + (b / mixedRadixPlace R (Fin.val r)) % R
      (Fin.val r) + η (Fin.castSucc r) = (v / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + η
      (Fin.succ r) * R (Fin.val r)) → η' (0 : Fin (k + 1)) = 0 → (∀ (r : Fin k), η' (Fin.succ r) ≤ 1 ∧
      (a' / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + (b' / mixedRadixPlace R (Fin.val r)) % R
      (Fin.val r) + η' (Fin.castSucc r) = (v / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + η'
      (Fin.succ r) * R (Fin.val r)) → η = η')) ∧ (∀ (W : Prod (∀ (i : Fin k),
      ZMod (B_pred (Fin.val i) + 1)) (∀ (i : Fin k), ZMod (B_pred (Fin.val i) + 1)) → ℕ),
      ∀ (U_mod : ℝ), (0 : ℝ) ≤ U_mod → (∀ (w : ∀ (i : Fin k), ZMod (B_pred (Fin.val i) + 1)),
      ((Finset.sum (Finset.univ : Finset (∀ (i : Fin k), ZMod (B_pred (Fin.val i) + 1))) (fun (x : ∀
      (i : Fin k), ZMod (B_pred (Fin.val i) + 1)) => W (Prod.mk x (w - x))) : ℕ) : ℝ) ≤ U_mod) →
      ∀ (r : ℕ), r < q → ((Finset.sum (Finset.filter (fun (ab : Prod ℕ ℕ) => Prod.fst ab + Prod.snd ab =
      r ∨ Prod.fst ab + Prod.snd ab = r + q) (Finset.product (Finset.range q) (Finset.range q))) (fun
      (ab : Prod ℕ ℕ) => W (Prod.mk (fun (i : Fin k) => ((((Prod.fst ab / mixedRadixPlace R
      (Fin.val i)) % R (Fin.val i)) % (B_pred (Fin.val i) + 1) : ℕ) : ZMod (B_pred (Fin.val i) + 1)))
      (fun (i : Fin k) => ((((Prod.snd ab / mixedRadixPlace R (Fin.val i)) % R (Fin.val i)) % (B_pred
      (Fin.val i) + 1) : ℕ) : ZMod (B_pred (Fin.val i) + 1))))) : ℕ) : ℝ) ≤
      ((f + 1 : ℕ) : ℝ) ^ k * U_mod) := by
  intro k B_pred hB f hf R hR q hq
  have hR2 : ∀ i, i < k → 2 ≤ R i := fun i hi => by rw [hR i]; have := hB i hi; nlinarith
  have hMR := mixedRadix_digits_and_carry k R hR2
  -- Split a base-(B * f) digit equation into residue and filler equations.
  have hdig : ∀ B, 2 ≤ B → ∀ x y z cin cout, x < B * f → y < B * f → z < B * f → cin ≤ 1 → cout ≤ 1 →
      x + y + cin = z + cout * (B * f) →
      (((x % B : ℕ) : ZMod B) + ((y % B : ℕ) : ZMod B) + (cin : ZMod B) = ((z % B : ℕ) : ZMod B)) ∧
      (x / B + y / B + (x % B + y % B + cin) / B = z / B + cout * f) ∧ ((x % B + y % B + cin) / B ≤ 1) := by
    intro B hB2 x y z cin cout hx hy hz hcin hcout heq
    have hBp : 0 < B := by omega
    have hΔ : (x % B + y % B + cin) / B ≤ 1 := by
      have := Nat.mod_lt x hBp; have := Nat.mod_lt y hBp; have := Nat.div_lt_of_lt_mul (by omega : x % B + y % B + cin < B * 2); omega
    have hrem : (x % B + y % B + cin) % B = z % B := by
      have hl : (x + y + cin) % B = (x % B + y % B + cin) % B := by
        rw [show x + y + cin = (x % B + y % B + cin) + B * (x / B + y / B) by linarith [Nat.mod_add_div x B, Nat.mod_add_div y B], Nat.add_mul_mod_self_left]
      have hr : (z + cout * (B * f)) % B = z % B := by
        rw [show z + cout * (B * f) = z + B * (cout * f) by ring, Nat.add_mul_mod_self_left]
      rw [← hl, congrArg (· % B) heq, hr]
    have hzm : ((x % B : ℕ) : ZMod B) + ((y % B : ℕ) : ZMod B) + (cin : ZMod B) = ((z % B : ℕ) : ZMod B) := by
      rw [← Nat.cast_add, ← Nat.cast_add, ← ZMod.natCast_mod _ B, hrem]
    have hdm := Nat.div_add_mod (x % B + y % B + cin) B; rw [hrem] at hdm
    have hfil := Nat.eq_of_mul_eq_mul_left hBp (by linarith [Nat.mod_add_div x B, Nat.mod_add_div y B, Nat.mod_add_div z B] :
      B * (x / B + y / B + (x % B + y % B + cin) / B) = B * (z / B + cout * f))
    exact ⟨hzm, hfil, hΔ⟩
  set P := mixedRadixPlace R
  let dig (a : ℕ) (r : Fin k) : ℕ := (a / P r.val) % R r.val
  constructor
  · -- Part 1: Single-sided non-boundary carry uniqueness.
    intro a ha b hb a' ha' b' hb' v hv c_top hct c_top' hct' hsum hsum' hfil_eq hfil_ne
    subst hq
    have hceq : ∀ η η' : Fin (k + 1) → ℕ, η 0 = 0 → (∀ r : Fin k, η (Fin.succ r) ≤ 1 ∧ dig a r + dig b r + η (Fin.castSucc r) = dig v r + η (Fin.succ r) * R r.val) →
        η' 0 = 0 → (∀ r : Fin k, η' (Fin.succ r) ≤ 1 ∧ dig a' r + dig b' r + η' (Fin.castSucc r) = dig v r + η' (Fin.succ r) * R r.val) → η = η' := by
      intro η η' h0 hs h0' hs'
      have hle1 : ∀ i, η i ≤ 1 ∧ η' i ≤ 1 := Fin.cases (by rw [h0, h0']; exact ⟨Nat.zero_le 1, Nat.zero_le 1⟩) fun r => ⟨(hs r).1, (hs' r).1⟩
      funext idx; cases idx using Fin.cases with
      | zero => exact h0.trans h0'.symm
      | succ r =>
        set B := B_pred r.val + 1; have hRp : 0 < R r.val := by have := hR2 r.val r.isLt; omega
        have hlt_d : ∀ x, dig x r < B * f := fun x => by rw [← hR r.val]; exact Nat.mod_lt _ hRp
        have h1 := hdig B (by have := hB r.val r.isLt; omega) (dig a r) (dig b r) (dig v r) (η (Fin.castSucc r)) (η (Fin.succ r))
          (hlt_d a) (hlt_d b) (hlt_d v) (hle1 _).1 (hs r).1 (by rw [← hR r.val]; exact (hs r).2)
        have h2 := hdig B (by have := hB r.val r.isLt; omega) (dig a' r) (dig b' r) (dig v r) (η' (Fin.castSucc r)) (η' (Fin.succ r))
          (hlt_d a') (hlt_d b') (hlt_d v) (hle1 _).2 (hs' r).1 (by rw [← hR r.val]; exact (hs' r).2)
        have hja : dig a r / B = dig a' r / B := hfil_eq r
        have hjne : dig a r / B ≠ dig v r / B := hfil_ne r
        have hjb1 : dig b r / B < f := Nat.div_lt_of_lt_mul (hlt_d b)
        have hjb2 : dig b' r / B < f := Nat.div_lt_of_lt_mul (hlt_d b')
        have hfe1 := h1.2.1; have hΔ1 := h1.2.2; have hfe2 := h2.2.1; have hΔ2 := h2.2.2
        have hc1 := (hs r).1; have hc2 := (hs' r).1
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have e1 : η (Fin.succ r) = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h
            · exact h
            · rw [h, one_mul] at hfe1; omega
          have e2 : η' (Fin.succ r) = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc2 with h | h
            · exact h
            · rw [h, one_mul, ← hja] at hfe2; omega
          exact e1.trans e2.symm
        · have e1 : η (Fin.succ r) = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h
            · rw [h, zero_mul, add_zero] at hfe1
              exact False.elim (ne_of_gt (lt_of_lt_of_le hgt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hfe1)
            · exact h
          have e2 : η' (Fin.succ r) = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc2 with h | h
            · rw [h, zero_mul, add_zero, ← hja] at hfe2
              exact False.elim (ne_of_gt (lt_of_lt_of_le hgt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hfe2)
            · exact h
          exact e1.trans e2.symm
    rcases (hMR.2.2.2 a ha b hb v hv 0 (Nat.zero_le 1) c_top hct).1.mp (by simpa using hsum) with ⟨η, hη0, hηl, hηs⟩
    rcases (hMR.2.2.2 a' ha' b' hb' v hv 0 (Nat.zero_le 1) c_top' hct').1.mp (by simpa using hsum') with ⟨η', hη'0, hη'l, hη's⟩
    exact ⟨by rw [← hηl, ← hη'l, hceq η η' hη0 hηs hη'0 hη's], hceq⟩
  · -- Part 2: Heterogeneous (f + 1)^k filler-smoothing upper bound.
    intro W U_mod hU_nn hW_ub r hr; subst hq
    set Pairs := (Finset.range (P k) ×ˢ Finset.range (P k)).filter fun ab => ab.1 + ab.2 = r ∨ ab.1 + ab.2 = r + P k
    let resMod (a : ℕ) (i : Fin k) : ZMod (B_pred i.val + 1) := ((dig a i % (B_pred i.val + 1) : ℕ) : ZMod (B_pred i.val + 1))
    let ηSeq (β : Fin k → Bool) (i : Fin (k + 1)) : ℕ := cond ((Fin.cons false β : Fin (k + 1) → Bool) i) 1 0
    have hη_le1 : ∀ β i, ηSeq β i ≤ 1 := fun β i => by dsimp only [ηSeq]; cases (Fin.cons false β : Fin (k + 1) → Bool) i <;> simp
    let wVec (β : Fin k → Bool) (i : Fin k) : ZMod (B_pred i.val + 1) := resMod r i - (ηSeq β (Fin.castSucc i) : ZMod (B_pred i.val + 1))
    let Fiber (β : Fin k → Bool) (x : ∀ i : Fin k, ZMod (B_pred i.val + 1)) :=
      Pairs.filter fun ab => resMod ab.1 = x ∧ resMod ab.2 = wVec β - x ∧
        ∀ i : Fin k, dig ab.1 i + dig ab.2 i + ηSeq β (Fin.castSucc i) = dig r i + ηSeq β (Fin.succ i) * R i.val
    have hcover : Pairs ⊆ Finset.univ.biUnion fun βx : (Fin k → Bool) × (∀ i : Fin k, ZMod (B_pred i.val + 1)) => Fiber βx.1 βx.2 := by
      intro ab hab
      have hp := Finset.mem_filter.mp hab
      have h1 := Finset.mem_range.mp (Finset.mem_product.mp hp.1).1
      have h2 := Finset.mem_range.mp (Finset.mem_product.mp hp.1).2
      rcases (show ∃ c_top, c_top ≤ 1 ∧ ab.1 + ab.2 + 0 = r + c_top * P k from by
        rcases hp.2 with h0 | h1'; exact ⟨0, by omega, by omega⟩; exact ⟨1, by omega, by omega⟩) with ⟨ct, hct, hsum⟩
      rcases (hMR.2.2.2 ab.1 h1 ab.2 h2 r hr 0 (Nat.zero_le 1) ct hct).1.mp hsum with ⟨η, hη0, _, hηs⟩
      let β : Fin k → Bool := fun i => decide (η (Fin.succ i) = 1)
      have hη_eq : ηSeq β = η := funext (Fin.cases (by simp [ηSeq, hη0]) fun i => by
        simp only [ηSeq, Fin.cons_succ, β]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hηs i).1 with h0 | h1'
        · simp [h0]
        · simp [h1'])
      have hm2 : resMod ab.2 = wVec β - resMod ab.1 := funext fun i => by
        have hRp : 0 < R i.val := by have := hR2 i.val i.isLt; omega
        have hlt_d : ∀ x, dig x i < (B_pred i.val + 1) * f := fun x => by rw [← hR i.val]; exact Nat.mod_lt _ hRp
        have hsp := hdig (B_pred i.val + 1) (by have := hB i.val i.isLt; omega) (dig ab.1 i) (dig ab.2 i) (dig r i)
          (ηSeq β (Fin.castSucc i)) (ηSeq β (Fin.succ i)) (hlt_d _) (hlt_d _) (hlt_d _) (hη_le1 _ _) (hη_le1 _ _) (by rw [← hR i.val, hη_eq]; exact (hηs i).2)
        simp only [Pi.sub_apply]; dsimp only [resMod, wVec]; rw [← hsp.1]; ring
      exact Finset.mem_biUnion.mpr ⟨(β, resMod ab.1), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hab, rfl, hm2, fun i => by rw [hη_eq]; exact (hηs i).2⟩⟩
    let j0 (i : Fin k) : ℕ := dig r i / (B_pred i.val + 1)
    have hj0 : ∀ i, j0 i < f := fun i => Nat.div_lt_of_lt_mul (by rw [← hR i.val]; exact Nat.mod_lt _ (by have := hR2 i.val i.isLt; omega))
    let hi (i : Fin k) (b : Bool) : ℕ := cond b (f - j0 i) (j0 i + 1)
    have hhi_sum : Finset.univ.sum (fun β : Fin k → Bool => Finset.univ.prod fun i => (hi i (β i) : ℝ)) = ((f + 1 : ℕ) : ℝ) ^ k := by
      rw [← Fintype.prod_sum (fun i b => (hi i b : ℝ))]
      have hs : ∀ i, Finset.univ.sum (fun b => (hi i b : ℝ)) = ((f + 1 : ℕ) : ℝ) := fun i => by
        have := hj0 i; simp only [Fintype.sum_bool, hi, Bool.cond_true, Bool.cond_false]; norm_cast; omega
      simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfib_le : ∀ β x, (Fiber β x).card ≤ Finset.univ.prod fun i => hi i (β i) := by
      intro β x
      let Δ_fn (i : Fin k) : ℕ := ((x i).val + (wVec β i - x i).val + ηSeq β (Fin.castSucc i)) / (B_pred i.val + 1)
      let CS (i : Fin k) := (Finset.range f ×ˢ Finset.range f).filter fun q => q.1 + q.2 + Δ_fn i = j0 i + cond (β i) 1 0 * f
      have hCS_le : ∀ i, (CS i).card ≤ hi i (β i) := fun i => by
        have hΔ1 : Δ_fn i ≤ 1 := by
          have := ZMod.val_lt (x i); have := ZMod.val_lt (wVec β i - x i); have := hη_le1 β (Fin.castSucc i)
          have := Nat.div_lt_of_lt_mul (by omega : (x i).val + (wVec β i - x i).val + ηSeq β (Fin.castSucc i) < (B_pred i.val + 1) * 2)
          dsimp only [Δ_fn]; omega
        rw [← Set.ncard_coe_finset]
        have hset : ((CS i : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = Set.ofPred fun q => q.1 < f ∧ q.2 < f ∧ q.1 + q.2 + Δ_fn i = j0 i + cond (β i) 1 0 * f := by
          ext q; simp only [CS, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred]; tauto
        rw [hset]; cases hbi : β i
        · simp only [Bool.cond_false, zero_mul, add_zero, hi]; rw [filler_carry_zero_ncard f hf (j0 i) (hj0 i) (Δ_fn i) hΔ1]; omega
        · simp only [Bool.cond_true, one_mul, hi]; rw [filler_carry_one_ncard f hf (j0 i) (hj0 i) (Δ_fn i) hΔ1]; have := hj0 i; omega
      have hinj : (Fiber β x).card ≤ (Fintype.piFinset CS).card := by
        apply Finset.card_le_card_of_injOn fun ab i => (dig ab.1 i / (B_pred i.val + 1), dig ab.2 i / (B_pred i.val + 1))
        · intro ab hab; have hf_m := Finset.mem_filter.mp hab
          apply Fintype.mem_piFinset.mpr; intro i
          have hRp : 0 < R i.val := by have := hR2 i.val i.isLt; omega
          have hlt_d : ∀ y, dig y i < (B_pred i.val + 1) * f := fun y => by rw [← hR i.val]; exact Nat.mod_lt _ hRp
          have hsp := hdig (B_pred i.val + 1) (by have := hB i.val i.isLt; omega) (dig ab.1 i) (dig ab.2 i) (dig r i)
            (ηSeq β (Fin.castSucc i)) (ηSeq β (Fin.succ i)) (hlt_d _) (hlt_d _) (hlt_d _) (hη_le1 _ _) (hη_le1 _ _) (by rw [← hR i.val]; exact hf_m.2.2.2 i)
          have hrx : dig ab.1 i % (B_pred i.val + 1) = (x i).val := by
            have h1 := congrArg ZMod.val (congrFun hf_m.2.1 i); dsimp only [resMod] at h1
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.succ_pos _))] at h1
          have hry : dig ab.2 i % (B_pred i.val + 1) = (wVec β i - x i).val := by
            have h2 := congrArg ZMod.val (congrFun hf_m.2.2.1 i); dsimp only [resMod] at h2
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.succ_pos _))] at h2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (hlt_d _)),
            Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (hlt_d _))⟩, ?_⟩
          dsimp only [Δ_fn]; rw [← hrx, ← hry, ← show ηSeq β (Fin.succ i) = cond (β i) 1 0 by simp [ηSeq]]; exact hsp.2.1
        · intro ab1 hab1 ab2 hab2 heq
          have hf1 := Finset.mem_filter.mp hab1; have hf2 := Finset.mem_filter.mp hab2
          have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hf1.1).1; have hp2 := Finset.mem_product.mp (Finset.mem_filter.mp hf2.1).1
          have hrec : ∀ a1 a2, a1 < P k → a2 < P k → resMod a1 = resMod a2 → (∀ i, dig a1 i / (B_pred i.val + 1) = dig a2 i / (B_pred i.val + 1)) → a1 = a2 := fun a1 a2 ha1 ha2 hres hdiv =>
            hMR.1 a1 ha1 a2 ha2 fun i => by
              have hmod : dig a1 i % (B_pred i.val + 1) = dig a2 i % (B_pred i.val + 1) := by
                have h := congrArg ZMod.val (congrFun hres i); dsimp only [resMod] at h
                rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.succ_pos _)), ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.succ_pos _))] at h
              have hd1 := Nat.div_add_mod (dig a1 i) (B_pred i.val + 1); rw [hdiv i, hmod] at hd1
              exact hd1.symm.trans (Nat.div_add_mod (dig a2 i) (B_pred i.val + 1))
          exact Prod.ext (hrec _ _ (Finset.mem_range.mp hp1.1) (Finset.mem_range.mp hp2.1) (hf1.2.1.trans hf2.2.1.symm) fun i => congrArg Prod.fst (congrFun heq i))
            (hrec _ _ (Finset.mem_range.mp hp1.2) (Finset.mem_range.mp hp2.2) (hf1.2.2.1.trans hf2.2.2.1.symm) fun i => congrArg Prod.snd (congrFun heq i))
      rw [Fintype.card_piFinset] at hinj; exact le_trans hinj (Finset.prod_le_prod fun i _ => hCS_le i)
    -- Sum over fibers via the cover inequality.
    have hbiU : ∀ S : Finset ((Fin k → Bool) × (∀ i : Fin k, ZMod (B_pred i.val + 1))),
        (S.biUnion fun βx => Fiber βx.1 βx.2).sum (fun ab => W (resMod ab.1, resMod ab.2)) ≤
        S.sum fun βx => (Fiber βx.1 βx.2).sum fun ab => W (resMod ab.1, resMod ab.2) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have := Finset.sum_union_inter (s₁ := Fiber a.1 a.2) (s₂ := s.biUnion fun βx => Fiber βx.1 βx.2) (f := fun ab => W (resMod ab.1, resMod ab.2))
        omega
    have hsum_nat : Pairs.sum (fun ab => W (resMod ab.1, resMod ab.2)) ≤
        Finset.univ.sum fun β : Fin k → Bool => Finset.univ.sum fun x : ∀ i : Fin k, ZMod (B_pred i.val + 1) =>
          W (x, wVec β - x) * Finset.univ.prod fun i => hi i (β i) := by
      have h3 : (Finset.univ : Finset ((Fin k → Bool) × (∀ i : Fin k, ZMod (B_pred i.val + 1)))).sum
          (fun βx => (Fiber βx.1 βx.2).sum fun ab => W (resMod ab.1, resMod ab.2)) ≤
          Finset.univ.sum fun βx : (Fin k → Bool) × (∀ i : Fin k, ZMod (B_pred i.val + 1)) =>
            W (βx.2, wVec βx.1 - βx.2) * Finset.univ.prod fun i => hi i (βx.1 i) :=
        Finset.sum_le_sum fun βx _ => by
          rw [Finset.sum_congr rfl (fun ab hab => by have hm := (Finset.mem_filter.mp hab).2; rw [hm.1, hm.2.1]),
            Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (hfib_le βx.1 βx.2)
      have h4 : Finset.univ.sum (fun βx : (Fin k → Bool) × (∀ i : Fin k, ZMod (B_pred i.val + 1)) =>
            W (βx.2, wVec βx.1 - βx.2) * Finset.univ.prod fun i => hi i (βx.1 i)) =
          Finset.univ.sum fun β : Fin k → Bool => Finset.univ.sum fun x : ∀ i : Fin k, ZMod (B_pred i.val + 1) =>
            W (x, wVec β - x) * Finset.univ.prod fun i => hi i (β i) := by rw [← Finset.univ_product_univ, Finset.sum_product]
      exact le_trans (le_trans (Finset.sum_le_sum_of_subset hcover) (hbiU Finset.univ)) (h4 ▸ h3)
    have hcast : ((Pairs.sum fun ab => W (resMod ab.1, resMod ab.2) : ℕ) : ℝ) ≤
        Finset.univ.sum fun β : Fin k → Bool => (Finset.univ.prod fun i => (hi i (β i) : ℝ)) *
          ((Finset.univ.sum fun x : ∀ i : Fin k, ZMod (B_pred i.val + 1) => W (x, wVec β - x) : ℕ) : ℝ) := by
      have hc : ((Pairs.sum fun ab => W (resMod ab.1, resMod ab.2) : ℕ) : ℝ) ≤
          ((Finset.univ.sum fun β : Fin k → Bool => Finset.univ.sum fun x : ∀ i : Fin k, ZMod (B_pred i.val + 1) =>
            W (x, wVec β - x) * Finset.univ.prod fun i => hi i (β i) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      refine le_trans hc (le_of_eq ?_)
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
      exact Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    calc ((Pairs.sum fun ab => W (resMod ab.1, resMod ab.2) : ℕ) : ℝ)
        ≤ Finset.univ.sum fun β : Fin k → Bool => (Finset.univ.prod fun i => (hi i (β i) : ℝ)) * U_mod :=
          le_trans hcast (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hW_ub (wVec β)) (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _))
      _ = ((f + 1 : ℕ) : ℝ) ^ k * U_mod := by rw [← Finset.sum_mul, hhi_sum]

/-- Applying any additive bijection U on ((ZMod (p + 1))²)^k together with strictly prefix-dependent
translations f_tr to pairwise-disjoint flat plane classes F_{i, s} yields twisted classes S(σ) with
exact product cardinalities ∏_i |F_{i, σ_i}|, pairwise disjointness, and modular sumset flatness in
[∏_i L_i, ∏_i U_{b, i}]. -/
theorem prefixTwisted_modular_props :
    ∀ (k : ℕ), ∀ (p : ℕ), ∀ (m : Fin k → ℕ), (∀ (i : Fin k), 1 ≤ m i) →
      ∀ (F : ∀ (i : Fin k), Fin (m i) → Set (Prod (ZMod (p + 1)) (ZMod (p + 1)))), (∀ (i : Fin k),
      ∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → ∀ (q : Prod (ZMod (p + 1)) (ZMod (p + 1))),
      ¬ (q ∈ F i s ∧ q ∈ F i s')) → ∀ (L : Fin k → ℝ), ∀ (U_b : Fin k →
      ℝ), (∀ (i : Fin k), (0 : ℝ) ≤ L i ∧ (∀ (a : ZMod (p + 1)), ∀ (b₀ : ZMod (p + 1)),
      ∀ (h : ZMod (m i)), L i ≤ (planeClassRepSum p (m i) (F i) (Prod.mk a b₀) h : ℝ) ∧
      (planeClassRepSum p (m i) (F i) (Prod.mk a b₀) h : ℝ) ≤ U_b i)) → ∀ (U : (Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))) → (Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1)))),
      Function.Bijective U → (∀ (v₁ : Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1))), ∀ (v₂ : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin k → (Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))) → Prod (ZMod (p + 1)) (ZMod (p + 1))), (∀ (i : Fin k),
      ∀ (x : Fin k → Prod (ZMod (p + 1)) (ZMod (p + 1))), ∀ (y : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), (∀ (j : Fin k), Fin.val j < Fin.val i → x j = y j) →
      f_tr i x = f_tr i y) → ∀ (S : (∀ (i : Fin k), Fin (m i)) → Set (Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1)))), (∀ (σ : ∀ (i : Fin k), Fin (m i)), ∀ (v : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), v ∈ S σ ↔ ∀ (i : Fin k),
      (U v) i - f_tr i (U v) ∈ F i (σ i)) → (∀ (σ : ∀ (i : Fin k), Fin (m i)), Set.ncard (S σ) =
      Finset.prod (Finset.univ : Finset (Fin k)) (fun (i : Fin k) => Set.ncard (F i (σ i)))) ∧
      (∀ (σ : ∀ (i : Fin k), Fin (m i)), ∀ (τ : ∀ (i : Fin k), Fin (m i)), σ ≠ τ → ∀ (v : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), ¬ (v ∈ S σ ∧ v ∈ S τ)) ∧ (∀ (w : Fin k →
      Prod (ZMod (p + 1)) (ZMod (p + 1))), ∀ (h : ∀ (i : Fin k), ZMod (m i)),
      Finset.prod (Finset.univ : Finset (Fin k)) L ≤ (vecClassRepSum k p m S w h : ℝ) ∧
      (vecClassRepSum k p m S w h : ℝ) ≤ Finset.prod (Finset.univ : Finset (Fin k)) U_b) := by
  intro k p m hm F hF_disj L U_b hF_flat U hU_bij hU_add f_tr hf_tr S hS
  let V := Fin k → ZMod (p + 1) × ZMod (p + 1)
  let T : (∀ i : Fin k, Fin (m i)) → Set V := fun σ => Set.ofPred (fun x => ∀ i, x i - f_tr i x ∈ F i (σ i))
  have hT := prefixTwisted_untwisted_props k p m hm F hF_disj L U_b hF_flat f_tr hf_tr T (fun σ x => Iff.rfl)
  have hST : ∀ σ v, v ∈ S σ ↔ U v ∈ T σ := hS
  have hcard : ∀ σ, Set.ncard (S σ) = Finset.univ.prod (fun i => Set.ncard (F i (σ i))) := fun σ => by
    have h1 := Set.toFinite (S σ); have h2 := Set.toFinite (T σ)
    rw [← hT.1 σ, Set.ncard_eq_toFinset_card (S σ) h1, Set.ncard_eq_toFinset_card (T σ) h2]
    apply Finset.card_bij (fun v hv => U v)
    · intro v hv; exact (Set.Finite.mem_toFinset h2).mpr ((hST σ v).mp ((Set.Finite.mem_toFinset h1).mp hv))
    · intro a ha b hb heq; exact hU_bij.1 heq
    · intro x hx; rcases hU_bij.2 x with ⟨v, rfl⟩
      exact ⟨v, (Set.Finite.mem_toFinset h1).mpr ((hST σ v).mpr ((Set.Finite.mem_toFinset h2).mp hx)), rfl⟩
  have hdisj : ∀ σ τ, σ ≠ τ → ∀ v, ¬ (v ∈ S σ ∧ v ∈ S τ) := fun σ τ hne v ⟨h1, h2⟩ =>
    hT.2.1 σ τ hne (U v) ⟨(hST σ v).mp h1, (hST τ v).mp h2⟩
  have hflat : ∀ w h, Finset.univ.prod L ≤ (vecClassRepSum k p m S w h : ℝ) ∧ (vecClassRepSum k p m S w h : ℝ) ≤ Finset.univ.prod U_b := by
    intro w h
    have heq : vecClassRepSum k p m S w h = vecClassRepSum k p m T (U w) h := Finset.sum_congr rfl (fun στ hστ => by
      let S1 : Set (V × V) := Set.ofPred (fun r => r.1 ∈ S στ.1 ∧ r.2 ∈ S στ.2 ∧ r.1 + r.2 = w)
      let S2 : Set (V × V) := Set.ofPred (fun r => r.1 ∈ T στ.1 ∧ r.2 ∈ T στ.2 ∧ r.1 + r.2 = U w)
      have h1 := Set.toFinite S1; have h2 := Set.toFinite S2
      rw [Set.ncard_eq_toFinset_card S1 h1, Set.ncard_eq_toFinset_card S2 h2]
      apply Finset.card_bij (fun r hr => (U r.1, U r.2))
      · intro r hr; have hr1 := (Set.Finite.mem_toFinset h1).mp hr
        exact (Set.Finite.mem_toFinset h2).mpr ⟨(hST στ.1 r.1).mp hr1.1, (hST στ.2 r.2).mp hr1.2.1, by rw [← hU_add, hr1.2.2]⟩
      · intro a ha b hb heq; exact Prod.ext (hU_bij.1 (congrArg Prod.fst heq)) (hU_bij.1 (congrArg Prod.snd heq))
      · intro r hr; have hr2 := (Set.Finite.mem_toFinset h2).mp hr
        rcases hU_bij.2 r.1 with ⟨v1, hv1⟩; rcases hU_bij.2 r.2 with ⟨v2, hv2⟩
        exact ⟨(v1, v2), (Set.Finite.mem_toFinset h1).mpr ⟨(hST στ.1 v1).mpr (hv1.symm ▸ hr2.1),
          (hST στ.2 v2).mpr (hv2.symm ▸ hr2.2.1), hU_bij.1 (by rw [hU_add, hv1, hv2, hr2.2.2])⟩, Prod.ext hv1 hv2⟩)
    rw [heq]; exact hT.2.2 (U w) h
  exact ⟨hcard, hdisj, hflat⟩

section
set_option autoImplicit false

/-- In a D-digit mixed-radix filler buffer, whenever the first summand's filler digit differs from
the target filler digit, the outgoing carry is uniquely determined by their order, and avoiding all
D target filler digits uniquely fixes the top carry, every intermediate carry, and all
coordinatewise residue sums. -/
theorem mixedRadixFiller_singleSided_carry_unique :
    ∀ (D : ℕ), ∀ (M_pred : Fin D → ℕ), ∀ (f : ℕ), (2 : ℕ) ≤ f → ∀ (B : Fin D →
      ℕ), (∀ (d : Fin D), B d = (M_pred d + (1 : ℕ)) * f) → ∀ (j_dig : ℕ → Fin D → ℕ), (∀ (x : ℕ),
      ∀ (d : Fin D), j_dig x d = ((x / mrPlace D B (Fin.val d)) % B d) / (M_pred d + (1 : ℕ))) →
      (∀ (v : ℕ), v < mrPlace D B D → ∀ (x₀ : ℕ), x₀ < mrPlace D B D → ∀ (y₀ : ℕ), y₀ < mrPlace D B D →
      ∀ (η : ℕ), η ≤ (1 : ℕ) → x₀ + y₀ = v + η * mrPlace D B D →
      ∀ (d : Fin D), (j_dig x₀ d < j_dig v d → (x₀ % mrPlace D B (Fin.val d +
      (1 : ℕ)) + y₀ % mrPlace D B (Fin.val d + (1 : ℕ))) / mrPlace D B (Fin.val d + (1 : ℕ)) =
      (0 : ℕ)) ∧ (j_dig v d < j_dig x₀ d → (x₀ % mrPlace D B (Fin.val d + (1 : ℕ)) + y₀ % mrPlace D B
      (Fin.val d + (1 : ℕ))) / mrPlace D B (Fin.val d + (1 : ℕ)) = (1 : ℕ))) ∧
      (∀ (v : ℕ), v < mrPlace D B D → ∀ (x₁ : ℕ), x₁ < mrPlace D B D → ∀ (y₁ : ℕ), y₁ < mrPlace D B D →
      ∀ (η₁ : ℕ), η₁ ≤ (1 : ℕ) → ∀ (x₂ : ℕ), x₂ < mrPlace D B D → ∀ (y₂ : ℕ), y₂ < mrPlace D B D →
      ∀ (η₂ : ℕ), η₂ ≤ (1 : ℕ) → x₁ + y₁ = v + η₁ * mrPlace D B D → x₂ + y₂ = v + η₂ * mrPlace D B D →
      (∀ (d : Fin D), j_dig x₁ d = j_dig x₂ d ∧ j_dig x₁ d ≠ j_dig v d) → η₁ = η₂ ∧
      (∀ (d : Fin D), (x₁ % mrPlace D B (Fin.val d + (1 : ℕ)) + y₁ % mrPlace D B (Fin.val d +
      (1 : ℕ))) / mrPlace D B (Fin.val d + (1 : ℕ)) = (x₂ % mrPlace D B (Fin.val d +
      (1 : ℕ)) + y₂ % mrPlace D B (Fin.val d + (1 : ℕ))) / mrPlace D B (Fin.val d + (1 : ℕ))) ∧
      (∀ (d : Fin D), mrModVec D M_pred f x₁ d + mrModVec D M_pred f y₁ d =
      mrModVec D M_pred f x₂ d + mrModVec D M_pred f y₂ d)) :=
  by
  intro D M_pred f hf B hB j_dig hj
  let mp := mrPlace D B; let Q := mp D
  have hB_eq : B = fun t => (M_pred t + 1) * f := funext hB
  have hB2 : ∀ d, 2 ≤ B d := fun d => by rw [hB d]; have := Nat.succ_pos (M_pred d); nlinarith
  have hBp : ∀ d, 0 < B d := fun d => by have := hB2 d; omega
  have hPpos : ∀ k, 0 < mp k := fun k => (mrPlace_props D B).2.2.2.1 (fun d => by have := hB2 d; omega) k
  have hcin_le : ∀ x y k, (x % mp k + y % mp k) / mp k ≤ 1 := fun x y k => by
    have hPk := hPpos k; have := Nat.mod_lt x hPk; have := Nat.mod_lt y hPk
    have := Nat.div_lt_of_lt_mul (show x % mp k + y % mp k < mp k * 2 by omega); omega
  have hsingle : ∀ v < Q, ∀ x₀ < Q, ∀ y₀ < Q, ∀ η ≤ 1, x₀ + y₀ = v + η * Q → ∀ d : Fin D,
      (j_dig x₀ d < j_dig v d → (x₀ % mp (d.val + 1) + y₀ % mp (d.val + 1)) / mp (d.val + 1) = 0) ∧
      (j_dig v d < j_dig x₀ d → (x₀ % mp (d.val + 1) + y₀ % mp (d.val + 1)) / mp (d.val + 1) = 1) := by
    intro v hv x₀ hx₀ y₀ hy₀ η hη hsum d
    have hrec := (mixedRadix_add_carry_iff D B hB2 x₀ hx₀ y₀ hy₀ v hv 0 (by omega) η hη).2.2 rfl hsum d
    set da := (x₀ / mp d.val) % B d; set db := (y₀ / mp d.val) % B d; set dv := (v / mp d.val) % B d
    set cout := (x₀ % mp (d.val + 1) + y₀ % mp (d.val + 1)) / mp (d.val + 1)
    have hda : da < (M_pred d + 1) * f := by rw [← hB d]; exact Nat.mod_lt _ (hBp d)
    have hdb : db < (M_pred d + 1) * f := by rw [← hB d]; exact Nat.mod_lt _ (hBp d)
    have hdv : dv < (M_pred d + 1) * f := by rw [← hB d]; exact Nat.mod_lt _ (hBp d)
    have hsp := fillerBuffer_digit_split_iff (M_pred d) f hf da hda db hdb dv hdv _ (hcin_le x₀ y₀ d.val) cout hrec.2
    have hfil := (hsp.2.mp (by rw [← hB d]; exact hrec.1)).2
    have hΔ := hsp.1; have hjy : db / (M_pred d + 1) < f := Nat.div_lt_of_lt_mul hdb; have hcout : cout ≤ 1 := hrec.2
    rw [hj x₀ d, hj v d]
    change (da / (M_pred d + 1) < dv / (M_pred d + 1) → cout = 0) ∧ (dv / (M_pred d + 1) < da / (M_pred d + 1) → cout = 1)
    constructor
    · intro hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcout with h0 | h1
      · exact h0
      · rw [h1, one_mul] at hfil; linarith
    · intro hgt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcout with h0 | h1
      · rw [h0, zero_mul, add_zero] at hfil
        exact absurd hgt (not_lt.mpr (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_of_eq hfil))))
      · exact h1
  refine ⟨hsingle, fun v hv x₁ hx₁ y₁ hy₁ η₁ hη₁ x₂ hx₂ y₂ hy₂ η₂ hη₂ hsum₁ hsum₂ hjavoid => ?_⟩
  have hcarry_eq : ∀ d : Fin D, (x₁ % mp (d.val + 1) + y₁ % mp (d.val + 1)) / mp (d.val + 1) =
      (x₂ % mp (d.val + 1) + y₂ % mp (d.val + 1)) / mp (d.val + 1) := fun d => by
    have h1 := hsingle v hv x₁ hx₁ y₁ hy₁ η₁ hη₁ hsum₁ d; have h2 := hsingle v hv x₂ hx₂ y₂ hy₂ η₂ hη₂ hsum₂ d
    rcases lt_or_gt_of_ne (hjavoid d).2 with hlt | hgt
    · rw [h1.1 hlt, h2.1 ((hjavoid d).1 ▸ hlt)]
    · rw [h1.2 hgt, h2.2 ((hjavoid d).1 ▸ hgt)]
  have hη_eq : η₁ = η₂ := by
    cases D with
    | zero =>
      have h0 : mrPlace 0 B 0 = 1 := (mrPlace_props 0 B).1
      change v < mrPlace 0 B 0 at hv; change x₁ < mrPlace 0 B 0 at hx₁; change y₁ < mrPlace 0 B 0 at hy₁
      change x₂ < mrPlace 0 B 0 at hx₂; change y₂ < mrPlace 0 B 0 at hy₂
      change x₁ + y₁ = v + η₁ * mrPlace 0 B 0 at hsum₁; change x₂ + y₂ = v + η₂ * mrPlace 0 B 0 at hsum₂
      rw [h0] at hv hx₁ hy₁ hx₂ hy₂ hsum₁ hsum₂; omega
    | succ n =>
      have hQpos := hPpos (n + 1)
      have h1 : (x₁ % mp (n + 1) + y₁ % mp (n + 1)) / mp (n + 1) = η₁ := by
        rw [Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hy₁, hsum₁, Nat.add_mul_div_right v η₁ hQpos, Nat.div_eq_of_lt hv, zero_add]
      have h2 : (x₂ % mp (n + 1) + y₂ % mp (n + 1)) / mp (n + 1) = η₂ := by
        rw [Nat.mod_eq_of_lt hx₂, Nat.mod_eq_of_lt hy₂, hsum₂, Nat.add_mul_div_right v η₂ hQpos, Nat.div_eq_of_lt hv, zero_add]
      exact h1.symm.trans ((hcarry_eq ⟨n, Nat.lt_succ_self n⟩).trans h2)
  refine ⟨hη_eq, hcarry_eq, fun d => ?_⟩
  have hcin_eq : (x₁ % mp d.val + y₁ % mp d.val) / mp d.val = (x₂ % mp d.val + y₂ % mp d.val) / mp d.val := by
    cases hk : d.val with
    | zero => simp [(mrPlace_props D B).1, mp, Nat.mod_one]
    | succ k' => exact hcarry_eq ⟨k', by omega⟩
  have hmod_sum : ∀ x y η, x < Q → y < Q → η ≤ 1 → x + y = v + η * Q →
      mrModVec D M_pred f x d + mrModVec D M_pred f y d + (((x % mp d.val + y % mp d.val) / mp d.val : ℕ) : ZMod (M_pred d + 1)) =
      mrModVec D M_pred f v d := fun x y η hx hy hη hsum => by
    have hrec := (mixedRadix_add_carry_iff D B hB2 x hx y hy v hv 0 (by omega) η hη).2.2 rfl hsum d
    have hsp := fillerBuffer_digit_split_iff (M_pred d) f hf
      ((x / mp d.val) % B d) (by rw [← hB d]; exact Nat.mod_lt _ (hBp d))
      ((y / mp d.val) % B d) (by rw [← hB d]; exact Nat.mod_lt _ (hBp d))
      ((v / mp d.val) % B d) (by rw [← hB d]; exact Nat.mod_lt _ (hBp d)) _ (hcin_le x y d.val) _ hrec.2
    have hm := (hsp.2.mp (by rw [← hB d]; exact hrec.1)).1
    dsimp only [mrModVec, mp]; rw [← hB_eq]; rw [hB d, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at hm; exact hm
  have hs1 := hmod_sum x₁ y₁ η₁ hx₁ hy₁ hη₁ hsum₁; rw [hcin_eq] at hs1
  exact add_right_cancel (hs1.trans (hmod_sum x₂ y₂ η₂ hx₂ hy₂ hη₂ hsum₂).symm)

end

section
set_option autoImplicit false

/-- Lifting a subset A of the D-coordinate mixed-radix residue product through the filler bases
(M_pred d + 1) * f multiplies its cardinality by f^D. -/
theorem mixedRadixFiller_lift_ncard :
    ∀ (D : ℕ), ∀ (M_pred : Fin D → ℕ), ∀ (f : ℕ), (2 : ℕ) ≤ f →
      ∀ (A : Set (∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ)))), Set.ncard (Set.ofPred (fun (a : ℕ) =>
      a < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D ∧
      mrModVec D M_pred f a ∈ A)) = f ^ D * Set.ncard A :=
  by
  intro D M_pred f hf A
  let B : Fin D → ℕ := fun t => (M_pred t + 1) * f
  let mp := mrPlace D B; let mv := mrModVec D M_pred f; let Q := mp D
  have hB2 : ∀ d, 2 ≤ B d := fun d => by have := Nat.succ_pos (M_pred d); dsimp only [B]; nlinarith
  have hBp : ∀ d, 0 < B d := fun d => by have := hB2 d; omega
  have hfinL : (Set.ofPred (fun a => a < Q ∧ mv a ∈ A)).Finite := (Set.finite_lt_nat Q).subset (fun _ ha => ha.1)
  have hfinA : A.Finite := Set.toFinite A
  change Set.ncard (Set.ofPred (fun a => a < Q ∧ mv a ∈ A)) = f ^ D * Set.ncard A
  rw [Set.ncard_eq_toFinset_card _ hfinL, Set.ncard_eq_toFinset_card _ hfinA,
      show f ^ D * hfinA.toFinset.card = ((Finset.univ : Finset (Fin D → Fin f)) ×ˢ hfinA.toFinset).card by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]
  let decJ : ℕ → Fin D → Fin f := fun a d => ⟨((a / mp d.val) % B d) / (M_pred d + 1), Nat.div_lt_of_lt_mul (Nat.mod_lt _ (hBp d))⟩
  apply Finset.card_bij (fun a _ => (decJ a, mv a))
  · intro a ha; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hfinA.mem_toFinset).mpr ((hfinL.mem_toFinset).mp ha).2⟩
  · intro a₁ h₁ a₂ h₂ heq
    rw [← (mixedRadix_encode_decode D B hB2).1 a₁ ((hfinL.mem_toFinset).mp h₁).1,
        ← (mixedRadix_encode_decode D B hB2).1 a₂ ((hfinL.mem_toFinset).mp h₂).1]
    apply Finset.sum_congr rfl; intro d _; have hPp := Nat.succ_pos (M_pred d)
    have hm1 : (a₁ / mp d.val) % (M_pred d + 1) = (a₂ / mp d.val) % (M_pred d + 1) := by
      have h := (ZMod.natCast_eq_natCast_iff' _ _ (M_pred d + 1)).mp (congrFun (congrArg Prod.snd heq) d)
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hPp), Nat.mod_eq_of_lt (Nat.mod_lt _ hPp)] at h
    have hmB : ((a₁ / mp d.val) % B d) % (M_pred d + 1) = ((a₂ / mp d.val) % B d) % (M_pred d + 1) := by
      dsimp only [B]; rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]; exact hm1
    have hdB : ((a₁ / mp d.val) % B d) / (M_pred d + 1) = ((a₂ / mp d.val) % B d) / (M_pred d + 1) :=
      congrArg Fin.val (congrFun (congrArg Prod.fst heq) d)
    rw [← Nat.div_add_mod ((a₁ / mp d.val) % B d) (M_pred d + 1), ← Nat.div_add_mod ((a₂ / mp d.val) % B d) (M_pred d + 1), hdB, hmB]
  · intro jx hjx
    let c : Fin D → ℕ := fun d => (jx.2 d).val + (M_pred d + 1) * (jx.1 d).val
    have hc : ∀ d, c d < B d := fun d => by have := ZMod.val_lt (jx.2 d); have := Nat.mul_le_mul_left (M_pred d + 1) (jx.1 d).isLt; dsimp only [c, B]; linarith
    let a := Finset.univ.sum (fun d : Fin D => c d * mp d.val)
    have hap := (mixedRadix_encode_decode D B hB2).2 c hc
    have hma : mv a = jx.2 := funext (fun d => by
      dsimp only [mv, mrModVec]
      rw [show (a / mp d.val) % (M_pred d + 1) = ((a / mp d.val) % B d) % (M_pred d + 1) by dsimp only [B]; rw [Nat.mod_mul_right_mod],
          hap.2 d]; dsimp only [c]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])
    have hja : decJ a = jx.1 := funext (fun d => Fin.ext (by
      dsimp only [decJ]; rw [hap.2 d]; dsimp only [c]; rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]))
    exact ⟨a, (hfinL.mem_toFinset).mpr ⟨hap.1, hma.symm ▸ (hfinA.mem_toFinset).mp (Finset.mem_product.mp hjx).2⟩, Prod.ext hja hma⟩

end

section
set_option autoImplicit false

/-- For a fixed target v, carry vector β, residue tuple x, and coordinatewise first-filler predicate
Pred, the number of mixed-radix pairs realizing x, β, and Pred equals the product over d of
mrPredFiberCount. -/
theorem mixedRadixFiller_pred_fiber_card :
    ∀ (D : ℕ), ∀ (M_pred : Fin D → ℕ), ∀ (f : ℕ), (2 : ℕ) ≤ f →
      ∀ (v : ℕ), v < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D → ∀ (β : Fin D → Bool),
      ∀ (x : ∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))), ∀ (Pred : Fin D → ℕ →
      Prop), Set.ncard (Set.ofPred (fun (q : Prod ℕ ℕ) => Prod.fst q < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D ∧ Prod.snd q < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D ∧ mrModVec D M_pred f (Prod.fst q) = x ∧
      mrModVec D M_pred f (Prod.snd q) = (fun (d : Fin D) =>
      mrModVec D M_pred f v d - ((cond ((Fin.cons false β : Fin (D + (1 : ℕ)) →
      Bool) (Fin.castSucc d)) (1 : ℕ) (0 : ℕ) : ℕ) : ZMod (M_pred d + (1 : ℕ)))) - x ∧
      (∀ (d : Fin D), Pred d (((Prod.fst q / mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d + (1 : ℕ)) * f)) / (M_pred d + (1 : ℕ)))) ∧
      (∀ (d : Fin D), (Prod.fst q / mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d + (1 : ℕ)) * f) + (Prod.snd q / mrPlace D (fun
      (t : Fin D) => (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d + (1 : ℕ)) * f) + cond
      ((Fin.cons false β : Fin (D + (1 : ℕ)) → Bool) (Fin.castSucc d)) (1 : ℕ) (0 : ℕ) =
      (v / mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d +
      (1 : ℕ)) * f) + cond ((Fin.cons false β : Fin (D + (1 : ℕ)) →
      Bool) (Fin.succ d)) (1 : ℕ) (0 : ℕ) * ((M_pred d + (1 : ℕ)) * f)))) =
      Finset.prod (Finset.univ : Finset (Fin D)) (fun (d : Fin D) =>
      mrPredFiberCount D M_pred f v β x Pred d) :=
  by
  classical
  intro D M_pred f hf v hv β x Pred
  let B : Fin D → ℕ := fun t => (M_pred t + 1) * f
  let mp := mrPlace D B; let mv := mrModVec D M_pred f; let Q := mp D
  have hB2 : ∀ d : Fin D, 2 ≤ B d := fun d => by have := Nat.succ_pos (M_pred d); dsimp only [B]; nlinarith
  have hBp : ∀ d : Fin D, 0 < B d := fun d => by have := hB2 d; omega
  let decF : ℕ → Fin D → Fin f := fun a d =>
    ⟨((a / mp d.val) % B d) / (M_pred d + 1), Nat.div_lt_of_lt_mul (Nat.mod_lt _ (hBp d))⟩
  let ηSeq : Fin (D + 1) → ℕ := fun i => cond ((Fin.cons false β : Fin (D + 1) → Bool) i) 1 0
  let wVec : ∀ d : Fin D, ZMod (M_pred d + 1) := fun d => mv v d - ((ηSeq (Fin.castSucc d) : ℕ) : ZMod (M_pred d + 1))
  let ΔVal : Fin D → ℕ := fun d => ((x d).val + ((wVec - x) d).val + ηSeq (Fin.castSucc d)) / (M_pred d + 1)
  let FilSet : Fin D → Finset (Fin f × Fin f) := fun d =>
    Finset.univ.filter (fun jj => Pred d jj.1.val ∧ jj.1.val + jj.2.val + ΔVal d = ((v / mp d.val) % B d) / (M_pred d + 1) + cond (β d) 1 0 * f)
  have hFil_card : ∀ d, (FilSet d).card = mrPredFiberCount D M_pred f v β x Pred d := fun d => by
    set Sf : Set (ℕ × ℕ) := Set.ofPred (fun q => q.1 < f ∧ q.2 < f ∧ Pred d q.1 ∧ q.1 + q.2 + ΔVal d = ((v / mp d.val) % B d) / (M_pred d + 1) + cond (β d) 1 0 * f)
    have hfin : Sf.Finite := ((Set.finite_lt_nat f).prod (Set.finite_lt_nat f)).subset (fun _ h => ⟨h.1, h.2.1⟩)
    change (FilSet d).card = Set.ncard Sf; rw [Set.ncard_eq_toFinset_card Sf hfin]
    apply Finset.card_bij (fun jj _ => (jj.1.val, jj.2.val))
    · intro jj hjj; have hp := (Finset.mem_filter.mp hjj).2; exact (hfin.mem_toFinset).mpr ⟨jj.1.isLt, jj.2.isLt, hp.1, hp.2⟩
    · intro j1 _ j2 _ h; exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · intro q hq; have hq' := (hfin.mem_toFinset).mp hq
      exact ⟨(⟨q.1, hq'.1⟩, ⟨q.2, hq'.2.1⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.2.2.1, hq'.2.2.2⟩, rfl⟩
  let FibSet : Set (ℕ × ℕ) := Set.ofPred (fun q => q.1 < Q ∧ q.2 < Q ∧ mv q.1 = x ∧ mv q.2 = wVec - x ∧
    (∀ d, Pred d (((q.1 / mp d.val) % B d) / (M_pred d + 1))) ∧
    (∀ d, (q.1 / mp d.val) % B d + (q.2 / mp d.val) % B d + ηSeq (Fin.castSucc d) = (v / mp d.val) % B d + ηSeq (Fin.succ d) * B d))
  have hFib_fin : FibSet.Finite := ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)).subset (fun _ h => ⟨h.1, h.2.1⟩)
  change Set.ncard FibSet = _; rw [Set.ncard_eq_toFinset_card FibSet hFib_fin]
  have hFib_eq : hFib_fin.toFinset = ((Finset.range Q) ×ˢ (Finset.range Q)).filter (fun q => mv q.1 = x ∧ mv q.2 = wVec - x ∧
      (∀ d, Pred d (((q.1 / mp d.val) % B d) / (M_pred d + 1))) ∧
      (∀ d, (q.1 / mp d.val) % B d + (q.2 / mp d.val) % B d + ηSeq (Fin.castSucc d) = (v / mp d.val) % B d + ηSeq (Fin.succ d) * B d)) := by
    ext q; simp only [hFib_fin.mem_toFinset, FibSet, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; tauto
  rw [hFib_eq, ← Finset.prod_congr rfl (fun d _ => hFil_card d), ← Fintype.card_piFinset FilSet]
  have hηle : ∀ i, ηSeq i ≤ 1 := fun i => by dsimp only [ηSeq]; cases (Fin.cons false β : Fin (D + 1) → Bool) i <;> simp
  apply Finset.card_bij (fun q _ d => (decF q.1 d, decF q.2 d))
  · intro q hq; rw [Fintype.mem_piFinset]; intro d; have hq1 := Finset.mem_filter.mp hq
    have hsp := fillerBuffer_digit_split_iff (M_pred d) f hf ((q.1 / mp d.val) % B d) (Nat.mod_lt _ (hBp d))
      ((q.2 / mp d.val) % B d) (Nat.mod_lt _ (hBp d)) ((v / mp d.val) % B d) (Nat.mod_lt _ (hBp d))
      (ηSeq (Fin.castSucc d)) (hηle _) (ηSeq (Fin.succ d)) (hηle _)
    have hfil := (hsp.2.mp (hq1.2.2.2.2 d)).2
    have hxr : ((q.1 / mp d.val) % B d) % (M_pred d + 1) = (x d).val := by
      rw [← congrFun hq1.2.1 d]; dsimp only [mv, mrModVec, B, mp]; rw [Nat.mod_mul_right_mod, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos _))]
    have hyr : ((q.2 / mp d.val) % B d) % (M_pred d + 1) = ((wVec - x) d).val := by
      rw [← congrFun hq1.2.2.1 d]; dsimp only [mv, mrModVec, B, mp]; rw [Nat.mod_mul_right_mod, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos _))]
    rw [hxr, hyr, show ηSeq (Fin.succ d) = cond (β d) 1 0 from by simp only [ηSeq, Fin.cons_succ]] at hfil
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1.2.2.2.1 d, hfil⟩
  · intro q1 h1 q2 h2 heq
    have h1f := Finset.mem_filter.mp h1; have h2f := Finset.mem_filter.mp h2
    have h1b := Finset.mem_product.mp h1f.1; have h2b := Finset.mem_product.mp h2f.1
    have hrec : ∀ a₁ a₂, a₁ < Q → a₂ < Q → mv a₁ = mv a₂ → decF a₁ = decF a₂ → a₁ = a₂ := fun a₁ a₂ ha₁ ha₂ hm hfl => by
      rw [← (mixedRadix_encode_decode D B hB2).1 a₁ ha₁, ← (mixedRadix_encode_decode D B hB2).1 a₂ ha₂]
      apply Finset.sum_congr rfl; intro d _; have hPp := Nat.succ_pos (M_pred d)
      have hm2 : (a₁ / mp d.val) % (M_pred d + 1) = (a₂ / mp d.val) % (M_pred d + 1) := by
        have h := (ZMod.natCast_eq_natCast_iff' _ _ (M_pred d + 1)).mp (congrFun hm d)
        rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hPp), Nat.mod_eq_of_lt (Nat.mod_lt _ hPp)] at h
      have hm3 : ((a₁ / mp d.val) % B d) % (M_pred d + 1) = ((a₂ / mp d.val) % B d) % (M_pred d + 1) := by
        dsimp only [B]; rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]; exact hm2
      have hd1 : ((a₁ / mp d.val) % B d) / (M_pred d + 1) = ((a₂ / mp d.val) % B d) / (M_pred d + 1) := congrArg Fin.val (congrFun hfl d)
      rw [← Nat.div_add_mod ((a₁ / mp d.val) % B d) (M_pred d + 1), ← Nat.div_add_mod ((a₂ / mp d.val) % B d) (M_pred d + 1), hd1, hm3]
    exact Prod.ext
      (hrec q1.1 q2.1 (Finset.mem_range.mp h1b.1) (Finset.mem_range.mp h2b.1) (h1f.2.1.trans h2f.2.1.symm) (funext (fun d => congrArg Prod.fst (congrFun heq d))))
      (hrec q1.2 q2.2 (Finset.mem_range.mp h1b.2) (Finset.mem_range.mp h2b.2) (h1f.2.2.1.trans h2f.2.2.1.symm) (funext (fun d => congrArg Prod.snd (congrFun heq d))))
  · intro gfun hgmem; rw [Fintype.mem_piFinset] at hgmem
    let ca : Fin D → ℕ := fun d => (x d).val + (M_pred d + 1) * (gfun d).1.val
    let cb : Fin D → ℕ := fun d => ((wVec - x) d).val + (M_pred d + 1) * (gfun d).2.val
    have hca : ∀ d, ca d < B d := fun d => by have := ZMod.val_lt (x d); have := Nat.mul_le_mul_left (M_pred d + 1) (gfun d).1.isLt; dsimp only [ca, B]; linarith
    have hcb : ∀ d, cb d < B d := fun d => by have := ZMod.val_lt ((wVec - x) d); have := Nat.mul_le_mul_left (M_pred d + 1) (gfun d).2.isLt; dsimp only [cb, B]; linarith
    set a := ∑ d : Fin D, ca d * mp d.val; set b := ∑ d : Fin D, cb d * mp d.val
    have hap := (mixedRadix_encode_decode D B hB2).2 ca hca; have hbp := (mixedRadix_encode_decode D B hB2).2 cb hcb
    have hma : mv a = x := funext (fun d => by
      dsimp only [mv, mrModVec]; rw [show (a / mp d.val) % (M_pred d + 1) = ((a / mp d.val) % B d) % (M_pred d + 1) by dsimp only [B]; rw [Nat.mod_mul_right_mod],
        hap.2 d]; dsimp only [ca]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])
    have hmb : mv b = wVec - x := funext (fun d => by
      dsimp only [mv, mrModVec]; rw [show (b / mp d.val) % (M_pred d + 1) = ((b / mp d.val) % B d) % (M_pred d + 1) by dsimp only [B]; rw [Nat.mod_mul_right_mod],
        hbp.2 d]; dsimp only [cb]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])
    have hfa : ∀ d, decF a d = (gfun d).1 := fun d => Fin.ext (by
      dsimp only [decF]; rw [hap.2 d]; dsimp only [ca]; rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add])
    have hfb : ∀ d, decF b d = (gfun d).2 := fun d => Fin.ext (by
      dsimp only [decF]; rw [hbp.2 d]; dsimp only [cb]; rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add])
    have hpred_a : ∀ d, Pred d (((a / mp d.val) % B d) / (M_pred d + 1)) := fun d => by
      have hd1 : ((a / mp d.val) % B d) / (M_pred d + 1) = (gfun d).1.val := congrArg Fin.val (hfa d)
      rw [hd1]; exact (Finset.mem_filter.mp (hgmem d)).2.1
    have hstep : ∀ d, (a / mp d.val) % B d + (b / mp d.val) % B d + ηSeq (Fin.castSucc d) = (v / mp d.val) % B d + ηSeq (Fin.succ d) * B d := fun d => by
      apply (fillerBuffer_digit_split_iff (M_pred d) f hf _ (Nat.mod_lt _ (hBp d)) _ (Nat.mod_lt _ (hBp d)) _ (Nat.mod_lt _ (hBp d)) _ (hηle _) _ (hηle _)).2.mpr
      have hm1 : ((a / mp d.val) % B d) % (M_pred d + 1) = (x d).val := by rw [hap.2 d]; dsimp only [ca]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have hm2 : ((b / mp d.val) % B d) % (M_pred d + 1) = ((wVec - x) d).val := by rw [hbp.2 d]; dsimp only [cb]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have hd1 : ((a / mp d.val) % B d) / (M_pred d + 1) = (gfun d).1.val := congrArg Fin.val (hfa d)
      have hd2 : ((b / mp d.val) % B d) / (M_pred d + 1) = (gfun d).2.val := congrArg Fin.val (hfb d)
      refine ⟨by rw [hm1, hm2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [B, wVec, mv, mrModVec, mp]; rw [Nat.mod_mul_right_mod]; simp only [Pi.sub_apply]; ring, ?_⟩
      rw [hm1, hm2, hd1, hd2, show ηSeq (Fin.succ d) = cond (β d) 1 0 from by simp only [ηSeq, Fin.cons_succ]]
      exact (Finset.mem_filter.mp (hgmem d)).2.2
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hap.1, Finset.mem_range.mpr hbp.1⟩, hma, hmb, hpred_a, hstep⟩,
      funext (fun d => Prod.ext (hfa d) (hfb d))⟩

end

section
set_option autoImplicit false

/-- Decomposes the cyclic pair convolution of a predicate-restricted mixed-radix filler-lifted pair
weight as a sum over carry vectors β and modular first summands x weighted by the product of
coordinatewise mrPredFiberCount values. -/
theorem mixedRadixFiller_pred_carry_fiber_sum :
    ∀ (D : ℕ), ∀ (M_pred : Fin D → ℕ), ∀ (f : ℕ), (2 : ℕ) ≤ f →
      ∀ (W : Prod (∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))) (∀ (d : Fin D),
      ZMod (M_pred d + (1 : ℕ))) → ℕ), ∀ (Pred : Fin D → ℕ → Prop), ∀ (W_lift : Prod ℕ ℕ →
      ℕ), (∀ (q : Prod ℕ ℕ), W_lift q = indicatorOne (Set.ofPred (fun (a : ℕ) =>
      a < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D)) (Prod.fst q) * indicatorOne
      (Set.ofPred (fun (b : ℕ) => b < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D)) (Prod.snd q) * Set.indicator (Set.ofPred (fun (ab : Prod ℕ ℕ) =>
      ∀ (d : Fin D), Pred d (((Prod.fst ab / mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d + (1 : ℕ)) * f)) / (M_pred d + (1 : ℕ)))))
      (Function.const (Prod ℕ ℕ) (1 : ℕ)) q * W (Prod.mk (mrModVec D M_pred f (Prod.fst q))
      (mrModVec D M_pred f (Prod.snd q)))) → ∀ (v : ℕ), v < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D → cycPairConv (mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D) W_lift v = Finset.sum (Finset.univ : Finset (Fin D →
      Bool)) (fun (β : Fin D → Bool) => Finset.sum (Finset.univ : Finset (∀ (d : Fin D),
      ZMod (M_pred d + (1 : ℕ)))) (fun (x : ∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))) =>
      W (Prod.mk x ((fun (d : Fin D) => mrModVec D M_pred f v d - ((cond ((Fin.cons false β : Fin (D +
      (1 : ℕ)) → Bool) (Fin.castSucc d)) (1 : ℕ) (0 : ℕ) : ℕ) : ZMod (M_pred d + (1 : ℕ)))) - x)) *
      Finset.prod (Finset.univ : Finset (Fin D)) (fun (d : Fin D) =>
      mrPredFiberCount D M_pred f v β x Pred d))) :=
  by
  classical
  intro D M_pred f hf W Pred W_lift hW_lift v hv
  let B : Fin D → ℕ := fun t => (M_pred t + 1) * f
  let mp := mrPlace D B; let mv := mrModVec D M_pred f; let Q := mp D
  have hB2 : ∀ d, 2 ≤ B d := fun d => by have := Nat.succ_pos (M_pred d); dsimp only [B]; nlinarith
  have hBp : ∀ d, 0 < B d := fun d => by have := hB2 d; omega
  have hQp : 0 < Q := (mrPlace_props D B).2.2.2.1 (fun d => by have := hB2 d; omega) D
  let PredA : ℕ → Prop := fun a => ∀ d, Pred d (((a / mp d.val) % B d) / (M_pred d + 1))
  have hsupp : ∀ q, W_lift q ≠ 0 → q.1 < Q ∧ q.2 < Q := fun q hq => by
    rw [hW_lift q] at hq; have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hq)
    exact ⟨by by_contra h; exact left_ne_zero_of_mul h1 (Set.indicator_of_notMem h _),
           by by_contra h; exact right_ne_zero_of_mul h1 (Set.indicator_of_notMem h _)⟩
  have hbox_W : ∀ a < Q, ∀ b < Q, W_lift (a, b) = if PredA a then W (mv a, mv b) else 0 := fun a ha b hb => by
    rw [hW_lift (a, b), indicatorOne, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    by_cases hp : PredA a
    · rw [Set.indicator_of_mem (show (a, b) ∈ Set.ofPred (fun ab : ℕ × ℕ => PredA ab.1) from hp)]; simp [hp, mv]
    · rw [Set.indicator_of_notMem (show (a, b) ∉ Set.ofPred (fun ab : ℕ × ℕ => PredA ab.1) from hp)]; simp [hp]
  set Box := (Finset.range Q) ×ˢ (Finset.range Q)
  have hpair : ∀ n, pairConv W_lift n = (Box.filter (fun q => q.1 + q.2 = n ∧ PredA q.1)).sum (fun q => W (mv q.1, mv q.2)) := fun n => by
    rw [pairConv_filter_lt Q W_lift hsupp n,
        show (Finset.HasAntidiagonal.antidiagonal n).filter (fun q => q.1 < Q ∧ q.2 < Q) = Box.filter (fun q => q.1 + q.2 = n) by
          ext q; simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Box, Finset.mem_product, Finset.mem_range]; tauto,
        Finset.sum_congr rfl (fun q hq => by have hb := Finset.mem_product.mp (Finset.mem_filter.mp hq).1; exact hbox_W q.1 (Finset.mem_range.mp hb.1) q.2 (Finset.mem_range.mp hb.2)),
        ← Finset.sum_filter, Finset.filter_filter]
  have hcyc : cycPairConv Q W_lift v = (Box.filter (fun q => (q.1 + q.2 = v ∨ q.1 + q.2 = v + Q) ∧ PredA q.1)).sum (fun q => W (mv q.1, mv q.2)) := by
    unfold cycPairConv; rw [hpair v, hpair (v + Q)]
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun q h1 h2 => by have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega))]
    congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  change cycPairConv Q W_lift v = _; rw [hcyc]
  let ηSeq : (Fin D → Bool) → Fin (D + 1) → ℕ := fun β i => cond ((Fin.cons false β : Fin (D + 1) → Bool) i) 1 0
  have hηle : ∀ β i, ηSeq β i ≤ 1 := fun β i => by dsimp only [ηSeq]; cases (Fin.cons false β : Fin (D + 1) → Bool) i <;> simp
  let wVec : (Fin D → Bool) → ∀ d, ZMod (M_pred d + 1) := fun β d => mv v d - ((ηSeq β (Fin.castSucc d) : ℕ) : ZMod (M_pred d + 1))
  let Fiber : (Fin D → Bool) → (∀ d, ZMod (M_pred d + 1)) → Finset (ℕ × ℕ) := fun β x =>
    Box.filter (fun q => mv q.1 = x ∧ mv q.2 = wVec β - x ∧ PredA q.1 ∧
      ∀ d, (q.1 / mp d.val) % B d + (q.2 / mp d.val) % B d + ηSeq β (Fin.castSucc d) = (v / mp d.val) % B d + ηSeq β (Fin.succ d) * B d)
  have hpart : Box.filter (fun q => (q.1 + q.2 = v ∨ q.1 + q.2 = v + Q) ∧ PredA q.1) =
      Finset.biUnion Finset.univ (fun βx : (Fin D → Bool) × (∀ d, ZMod (M_pred d + 1)) => Fiber βx.1 βx.2) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Fiber]; constructor
    · rintro ⟨hqb, hsum, hpa⟩
      have hq1 := Finset.mem_range.mp (Finset.mem_product.mp hqb).1; have hq2 := Finset.mem_range.mp (Finset.mem_product.mp hqb).2
      have htop : ∃ η_top ≤ 1, q.1 + q.2 = v + η_top * Q := by
        rcases hsum with h0 | h1
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
      rcases htop with ⟨η_top, htle, hqs⟩
      rcases (mixedRadix_add_carry_iff D B hB2 q.1 hq1 q.2 hq2 v hv 0 (by omega) η_top htle).1.mp (by simpa using hqs) with ⟨η, hη0, _, hηs⟩
      let β : Fin D → Bool := fun d => decide (η (Fin.succ d) = 1)
      have hη_eq : ηSeq β = η := funext (Fin.cases (by simp [ηSeq, hη0]) (fun d => by
        simp only [ηSeq, Fin.cons_succ, β]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hηs d).1 with h0 | h1 <;> simp_all))
      have hm2 : mv q.2 = wVec β - mv q.1 := funext (fun d => by
        have hsp := fillerBuffer_digit_split_iff (M_pred d) f hf ((q.1 / mp d.val) % B d) (Nat.mod_lt _ (hBp d))
          ((q.2 / mp d.val) % B d) (Nat.mod_lt _ (hBp d)) ((v / mp d.val) % B d) (Nat.mod_lt _ (hBp d))
          (ηSeq β (Fin.castSucc d)) (hηle β _) (ηSeq β (Fin.succ d)) (hηle β _)
        have hm := (hsp.2.mp (by rw [hη_eq]; exact (hηs d).2)).1
        dsimp only [B, mp] at hm; rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at hm
        simp only [Pi.sub_apply]; dsimp only [mv, mrModVec, wVec, B]; rw [← hm]; ring)
      exact ⟨(β, mv q.1), hqb, rfl, hm2, hpa, fun d => by rw [hη_eq]; exact (hηs d).2⟩
    · rintro ⟨⟨β, _⟩, hqb, _, _, hpa, hst⟩
      refine ⟨hqb, ?_, hpa⟩
      have hsum_eq : q.1 + q.2 + 0 = v + ηSeq β (Fin.last D) * Q :=
        (mixedRadix_add_carry_iff D B hB2 q.1 (Finset.mem_range.mp (Finset.mem_product.mp hqb).1)
          q.2 (Finset.mem_range.mp (Finset.mem_product.mp hqb).2) v hv 0 (by omega) (ηSeq β (Fin.last D)) (hηle β _)).1.mpr
          ⟨ηSeq β, by simp [ηSeq], rfl, fun d => ⟨hηle β _, hst d⟩⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hηle β (Fin.last D)) with h0 | h1
      · left; rw [h0] at hsum_eq; omega
      · right; rw [h1] at hsum_eq; omega
  let Ix := (Fin D → Bool) × (∀ d, ZMod (M_pred d + 1))
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset Ix) : Set Ix) (fun βx => Fiber βx.1 βx.2) := by
    intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro q hq1 hq2
    have hf1 := Finset.mem_filter.mp hq1; have hf2 := Finset.mem_filter.mp hq2; have hqb := Finset.mem_product.mp hf1.1
    have hη_eq : ηSeq p1.1 = ηSeq p2.1 :=
      (mixedRadix_add_carry_iff D B hB2 q.1 (Finset.mem_range.mp hqb.1) q.2 (Finset.mem_range.mp hqb.2) v hv 0 (by omega) 0 (by omega)).2.1
        (ηSeq p1.1) (ηSeq p2.1) (by simp [ηSeq]) (fun d => ⟨hηle p1.1 _, hf1.2.2.2.2 d⟩)
        (by simp [ηSeq]) (fun d => ⟨hηle p2.1 _, hf2.2.2.2.2 d⟩)
    exact hne (Prod.ext (funext (fun d => by have h := congrFun hη_eq (Fin.succ d); simp only [ηSeq, Fin.cons_succ] at h; cases hb1 : p1.1 d <;> cases hb2 : p2.1 d <;> simp_all)) (hf1.2.1.symm.trans hf2.2.1))
  rw [hpart, Finset.sum_biUnion hdisj, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro β _; apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_congr rfl (fun q hq => by have hf' := Finset.mem_filter.mp hq; rw [hf'.2.1, hf'.2.2.1]),
      Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
  rw [← mixedRadixFiller_pred_fiber_card D M_pred f hf v hv β x Pred]
  have hfinF : (Set.ofPred (fun q : ℕ × ℕ => q.1 < Q ∧ q.2 < Q ∧ mv q.1 = x ∧ mv q.2 = wVec β - x ∧ PredA q.1 ∧
      ∀ d, (q.1 / mp d.val) % B d + (q.2 / mp d.val) % B d + ηSeq β (Fin.castSucc d) = (v / mp d.val) % B d + ηSeq β (Fin.succ d) * B d)).Finite :=
    ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)).subset (fun _ hq => ⟨hq.1, hq.2.1⟩)
  change (Fiber β x).card = Set.ncard _; rw [Set.ncard_eq_toFinset_card _ hfinF]
  congr 1; ext q; simp only [Fiber, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hfinF.mem_toFinset, Set.mem_ofPred_eq]; tauto

end

section
set_option autoImplicit false

/-- If a pair weight on the D-digit mixed-radix residue product has modular convolution uniformly in
[L, U_b] with L ≥ 0, then its filler-buffered lift has cyclic convolution in [(f - 1)^D L, (f + 1)^D
U_b] and boundary-filler cyclic convolution at most 2 D (f + 1)^(D - 1) U_b. -/
theorem mixedRadixFiller_cycPairConv_and_boundary_bounds :
    ∀ (D : ℕ), (1 : ℕ) ≤ D → ∀ (M_pred : Fin D → ℕ), ∀ (f : ℕ), (2 : ℕ) ≤ f →
      ∀ (W : Prod (∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))) (∀ (d : Fin D),
      ZMod (M_pred d + (1 : ℕ))) → ℕ), ∀ (L : ℝ), (0 : ℝ) ≤ L →
      ∀ (U_b : ℝ), (∀ (w : ∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))), L ≤
      ((Finset.sum (Finset.univ : Finset (∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ)))) (fun (x : ∀
      (d : Fin D), ZMod (M_pred d + (1 : ℕ))) => W (Prod.mk x (w - x))) : ℕ) : ℝ) ∧
      ((Finset.sum (Finset.univ : Finset (∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ)))) (fun (x : ∀
      (d : Fin D), ZMod (M_pred d + (1 : ℕ))) => W (Prod.mk x (w - x))) : ℕ) : ℝ) ≤ U_b) →
      ∀ (v : ℕ), v < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D →
      ((f - (1 : ℕ) : ℕ) : ℝ) ^ D * L ≤ (cycPairConv (mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D) (fun (q : Prod ℕ ℕ) => indicatorOne (Set.ofPred (fun (a : ℕ) =>
      a < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D)) (Prod.fst q) * indicatorOne
      (Set.ofPred (fun (b : ℕ) => b < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D)) (Prod.snd q) * W (Prod.mk (mrModVec D M_pred f (Prod.fst q))
      (mrModVec D M_pred f (Prod.snd q)))) v : ℝ) ∧ (cycPairConv (mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D) (fun (q : Prod ℕ ℕ) => indicatorOne (Set.ofPred (fun (a : ℕ) =>
      a < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D)) (Prod.fst q) * indicatorOne
      (Set.ofPred (fun (b : ℕ) => b < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D)) (Prod.snd q) * W (Prod.mk (mrModVec D M_pred f (Prod.fst q))
      (mrModVec D M_pred f (Prod.snd q)))) v : ℝ) ≤ ((f + (1 : ℕ) : ℕ) : ℝ) ^ D * U_b ∧
      (cycPairConv (mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D) (fun (q : Prod ℕ ℕ) =>
      indicatorOne (Set.ofPred (fun (a : ℕ) => a < mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) D)) (Prod.fst q) * indicatorOne (Set.ofPred (fun (b : ℕ) =>
      b < mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) D)) (Prod.snd q) * Set.indicator
      (Set.ofPred (fun (ab : Prod ℕ ℕ) => ∃ (d : Fin D), ((Prod.fst ab / mrPlace D (fun (t : Fin D) =>
      (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d + (1 : ℕ)) * f)) / (M_pred d + (1 : ℕ)) =
      ((v / mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d +
      (1 : ℕ)) * f)) / (M_pred d + (1 : ℕ)))) (Function.const (Prod ℕ ℕ) (1 : ℕ)) q * W (Prod.mk
      (mrModVec D M_pred f (Prod.fst q)) (mrModVec D M_pred f (Prod.snd q)))) v : ℝ) ≤
      ((2 : ℕ) * D : ℝ) * ((f + (1 : ℕ) : ℕ) : ℝ) ^ (D - (1 : ℕ)) * U_b :=
  by
  classical
  intro D hD M_pred f hf W L hL U_b hW_bds v hv
  let B : Fin D → ℕ := fun t => (M_pred t + 1) * f
  let mp := mrPlace D B; let mv := mrModVec D M_pred f; let Q := mp D
  let fc := mrPredFiberCount D M_pred f v
  have hB2 : ∀ d, 2 ≤ B d := fun d => by have := Nat.succ_pos (M_pred d); dsimp only [B]; nlinarith
  have hBp : ∀ d, 0 < B d := fun d => by have := hB2 d; omega
  let jdig : ℕ → Fin D → ℕ := fun a d => ((a / mp d.val) % B d) / (M_pred d + 1)
  have hjv : ∀ d, jdig v d < f := fun d => Nat.div_lt_of_lt_mul (Nat.mod_lt _ (hBp d))
  let lo : Fin D → Bool → ℕ := fun d b => cond b (f - jdig v d - 1) (jdig v d)
  let hi : Fin D → Bool → ℕ := fun d b => cond b (f - jdig v d) (jdig v d + 1)
  let wVec : (Fin D → Bool) → ∀ d : Fin D, ZMod (M_pred d + 1) := fun β d =>
    mv v d - ((cond ((Fin.cons false β : Fin (D + 1) → Bool) (Fin.castSucc d)) 1 0 : ℕ) : ZMod (M_pred d + 1))
  let W0 : ℕ × ℕ → ℕ := fun q => indicatorOne (Set.ofPred (· < Q)) q.1 * indicatorOne (Set.ofPred (· < Q)) q.2 * W (mv q.1, mv q.2)
  have hTrue_bds : ∀ β x d, lo d (β d) ≤ fc β x (fun _ _ => True) d ∧ fc β x (fun _ _ => True) d ≤ hi d (β d) := fun β x d => by
    let cin := cond ((Fin.cons false β : Fin (D + 1) → Bool) (Fin.castSucc d)) 1 0
    have hcin : cin ≤ 1 := by dsimp only [cin]; cases (Fin.cons false β : Fin (D + 1) → Bool) (Fin.castSucc d) <;> simp
    set Δ := ((x d).val + (wVec β d - x d).val + cin) / (M_pred d + 1) with hΔ_def
    have hΔ : Δ ≤ 1 := by
      have := ZMod.val_lt (x d); have := ZMod.val_lt (wVec β d - x d)
      have := Nat.div_lt_of_lt_mul (by omega : (x d).val + (wVec β d - x d).val + cin < (M_pred d + 1) * 2); rw [hΔ_def]; omega
    have hj := hjv d
    cases hbd : β d
    · have hfc : fc β x (fun _ _ => True) d = Set.ncard (Set.ofPred (fun q : ℕ × ℕ => q.1 < f ∧ q.2 < f ∧ q.1 + q.2 + Δ = jdig v d)) := by
        dsimp only [fc, mrPredFiberCount]; simp only [hbd, Bool.cond_false, zero_mul, add_zero, true_and]; rfl
      rw [hfc, filler_carry_zero_ncard f hf (jdig v d) hj Δ hΔ]; simp only [lo, hi, Bool.cond_false]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hΔ with h | h <;> (rw [h]; omega)
    · have hfc : fc β x (fun _ _ => True) d = Set.ncard (Set.ofPred (fun q : ℕ × ℕ => q.1 < f ∧ q.2 < f ∧ q.1 + q.2 + Δ = jdig v d + f)) := by
        dsimp only [fc, mrPredFiberCount]; simp only [hbd, Bool.cond_true, one_mul, true_and]; rfl
      rw [hfc, filler_carry_one_ncard f hf (jdig v d) hj Δ hΔ]; simp only [lo, hi, Bool.cond_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hΔ with h | h <;> (rw [h]; omega)
  have hlo_sum : ∑ β : Fin D → Bool, ∏ d : Fin D, (lo d (β d) : ℝ) = ((f - 1 : ℕ) : ℝ) ^ D := by
    rw [← Fintype.prod_sum (fun d b => (lo d b : ℝ))]
    have hs : ∀ d, ∑ b : Bool, (lo d b : ℝ) = ((f - 1 : ℕ) : ℝ) := fun d => by have := hjv d; simp only [Fintype.sum_bool, lo, Bool.cond_true, Bool.cond_false]; norm_cast; omega
    simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hhi_sum : ∑ β : Fin D → Bool, ∏ d : Fin D, (hi d (β d) : ℝ) = ((f + 1 : ℕ) : ℝ) ^ D := by
    rw [← Fintype.prod_sum (fun d b => (hi d b : ℝ))]
    have hs : ∀ d, ∑ b : Bool, (hi d b : ℝ) = ((f + 1 : ℕ) : ℝ) := fun d => by have := hjv d; simp only [Fintype.sum_bool, hi, Bool.cond_true, Bool.cond_false]; norm_cast; omega
    simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Full lift cyclic convolution bounds
  have hfull_eq : cycPairConv Q W0 v = ∑ β : Fin D → Bool, ∑ x, W (x, wVec β - x) * ∏ d, fc β x (fun _ _ => True) d :=
    mixedRadixFiller_pred_carry_fiber_sum D M_pred f hf W (fun _ _ => True) W0 (fun q => by
      have : Set.indicator (Set.ofPred (fun _ : ℕ × ℕ => ∀ _ : Fin D, True)) (Function.const (ℕ × ℕ) 1) q = 1 := by rw [Set.indicator_of_mem (fun _ => trivial)]; rfl
      dsimp only [W0]; rw [this, mul_one]) v hv
  have hflat : ((f - 1 : ℕ) : ℝ) ^ D * L ≤ (cycPairConv Q W0 v : ℝ) ∧ (cycPairConv Q W0 v : ℝ) ≤ ((f + 1 : ℕ) : ℝ) ^ D * U_b := by
    rw [hfull_eq]; simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]; constructor
    · calc ((f - 1 : ℕ) : ℝ) ^ D * L = ∑ β : Fin D → Bool, (∏ d, (lo d (β d) : ℝ)) * L := by rw [← Finset.sum_mul, hlo_sum]
        _ ≤ ∑ β : Fin D → Bool, (∏ d, (lo d (β d) : ℝ)) * ∑ x, (W (x, wVec β - x) : ℝ) :=
            Finset.sum_le_sum (fun β _ => mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_sum] using (hW_bds (wVec β)).1) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
        _ = ∑ β : Fin D → Bool, ∑ x, (W (x, wVec β - x) : ℝ) * ∏ d, (lo d (β d) : ℝ) :=
            Finset.sum_congr rfl (fun β _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
        _ ≤ ∑ β : Fin D → Bool, ∑ x, (W (x, wVec β - x) : ℝ) * ∏ d, (fc β x (fun _ _ => True) d : ℝ) :=
            Finset.sum_le_sum (fun β _ => Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
              (by rw [← Nat.cast_prod, ← Nat.cast_prod]; exact Nat.cast_le.mpr (Finset.prod_le_prod (fun d _ => (hTrue_bds β x d).1))) (Nat.cast_nonneg _)))
    · calc ∑ β : Fin D → Bool, ∑ x, (W (x, wVec β - x) : ℝ) * ∏ d, (fc β x (fun _ _ => True) d : ℝ)
          ≤ ∑ β : Fin D → Bool, ∑ x, (W (x, wVec β - x) : ℝ) * ∏ d, (hi d (β d) : ℝ) :=
            Finset.sum_le_sum (fun β _ => Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
              (by rw [← Nat.cast_prod, ← Nat.cast_prod]; exact Nat.cast_le.mpr (Finset.prod_le_prod (fun d _ => (hTrue_bds β x d).2))) (Nat.cast_nonneg _)))
        _ = ∑ β : Fin D → Bool, (∏ d, (hi d (β d) : ℝ)) * ∑ x, (W (x, wVec β - x) : ℝ) :=
            Finset.sum_congr rfl (fun β _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
        _ ≤ ∑ β : Fin D → Bool, (∏ d, (hi d (β d) : ℝ)) * U_b :=
            Finset.sum_le_sum (fun β _ => mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_sum] using (hW_bds (wVec β)).2) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
        _ = ((f + 1 : ℕ) : ℝ) ^ D * U_b := by rw [← Finset.sum_mul, hhi_sum]
  refine ⟨hflat.1, hflat.2, ?_⟩
  -- Boundary-filler bound via union over d* : Fin D
  let ind1 : Set (ℕ × ℕ) → ℕ × ℕ → ℕ := fun S => Set.indicator S (Function.const (ℕ × ℕ) 1)
  let W_bd : ℕ × ℕ → ℕ := fun q => indicatorOne (Set.ofPred (· < Q)) q.1 * indicatorOne (Set.ofPred (· < Q)) q.2 *
    ind1 (Set.ofPred (fun ab => ∃ d, jdig ab.1 d = jdig v d)) q * W (mv q.1, mv q.2)
  let W_c : Fin D → ℕ × ℕ → ℕ := fun ds q => indicatorOne (Set.ofPred (· < Q)) q.1 * indicatorOne (Set.ofPred (· < Q)) q.2 *
    ind1 (Set.ofPred (fun ab => ∀ d, d = ds → jdig ab.1 d = jdig v d)) q * W (mv q.1, mv q.2)
  have hbd_le : cycPairConv Q W_bd v ≤ ∑ ds : Fin D, cycPairConv Q (W_c ds) v := by
    have hpt : ∀ q, W_bd q ≤ ∑ ds : Fin D, W_c ds q := fun q => by
      by_cases hex : ∃ d, jdig q.1 d = jdig v d
      · rcases hex with ⟨d0, hd0⟩
        have h1 : q ∈ Set.ofPred (fun ab : ℕ × ℕ => ∃ d, jdig ab.1 d = jdig v d) := ⟨d0, hd0⟩
        have h2 : q ∈ Set.ofPred (fun ab : ℕ × ℕ => ∀ d, d = d0 → jdig ab.1 d = jdig v d) := fun _ h => h ▸ hd0
        have heq : W_bd q = W_c d0 q := by dsimp only [W_bd, W_c, ind1]; rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        exact heq ▸ Finset.single_le_sum (f := fun ds => W_c ds q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d0)
      · dsimp only [W_bd, ind1]; rw [Set.indicator_of_notMem hex]; simp
    have hp : ∀ n, pairConv W_bd n ≤ ∑ ds : Fin D, pairConv (W_c ds) n := fun n => by
      unfold pairConv; rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun q _ => hpt q)
    unfold cycPairConv; rw [Finset.sum_add_distrib]; exact Nat.add_le_add (hp v) (hp (v + Q))
  have hcoord : ∀ ds : Fin D, (cycPairConv Q (W_c ds) v : ℝ) ≤ (2 : ℝ) * ((f + 1 : ℕ) : ℝ) ^ (D - 1) * U_b := fun ds => by
    let Pred : Fin D → ℕ → Prop := fun d j => d = ds → j = jdig v d
    rw [mixedRadixFiller_pred_carry_fiber_sum D M_pred f hf W Pred (W_c ds) (fun _ => rfl) v hv]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
    let hi' : Fin D → Bool → ℕ := fun d b => if d = ds then 1 else hi d b
    have hbd_c : ∀ β x d, fc β x Pred d ≤ hi' d (β d) := fun β x d => by
      by_cases hdd : d = ds
      · rw [show hi' d (β d) = 1 by simp only [hi', hdd, ↓reduceIte]]
        dsimp only [fc, mrPredFiberCount]
        refine (Set.ncard_le_one ?_).mpr ?_
        · exact ((Set.finite_lt_nat f).prod (Set.finite_lt_nat f)).subset (fun _ h => ⟨h.1, h.2.1⟩)
        · intro q1 hq1 q2 hq2; have := hq1.2.2.1 hdd; have := hq2.2.2.1 hdd; have := hq1.2.2.2; have := hq2.2.2.2
          exact Prod.ext (by omega) (by omega)
      · simp only [hi', hdd, ↓reduceIte]
        rw [show fc β x Pred d = fc β x (fun _ _ => True) d by dsimp only [fc, mrPredFiberCount, Pred]; congr 1; ext q; simp [hdd]]
        exact (hTrue_bds β x d).2
    have hhi'_sum : ∑ β : Fin D → Bool, ∏ d : Fin D, (hi' d (β d) : ℝ) = (2 : ℝ) * ((f + 1 : ℕ) : ℝ) ^ (D - 1) := by
      rw [← Fintype.prod_sum (fun d b => (hi' d b : ℝ))]
      have ht : ∀ d, ∑ b : Bool, (hi' d b : ℝ) = if d = ds then (2 : ℝ) else ((f + 1 : ℕ) : ℝ) := fun d => by
        by_cases hdd : d = ds
        · simp only [Fintype.sum_bool, hi', hdd, ↓reduceIte]; norm_num
        · have := hjv d; simp only [Fintype.sum_bool, hi', hdd, ↓reduceIte, hi, Bool.cond_true, Bool.cond_false]; norm_cast; omega
      rw [Finset.prod_congr rfl (fun d _ => ht d), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ds)]
      simp only [↓reduceIte]; congr 1
      rw [Finset.prod_congr rfl (g := fun _ => ((f + 1 : ℕ) : ℝ)) (fun d hd => by simp only [(Finset.mem_erase.mp hd).1, ↓reduceIte]),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ds), Finset.card_univ, Fintype.card_fin]
    calc ∑ β : Fin D → Bool, ∑ x, (W (x, wVec β - x) : ℝ) * ∏ d, (fc β x Pred d : ℝ)
        ≤ ∑ β : Fin D → Bool, ∑ x, (W (x, wVec β - x) : ℝ) * ∏ d, (hi' d (β d) : ℝ) :=
          Finset.sum_le_sum (fun β _ => Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
            (by rw [← Nat.cast_prod, ← Nat.cast_prod]; exact Nat.cast_le.mpr (Finset.prod_le_prod (fun d _ => hbd_c β x d))) (Nat.cast_nonneg _)))
      _ = ∑ β : Fin D → Bool, (∏ d, (hi' d (β d) : ℝ)) * ∑ x, (W (x, wVec β - x) : ℝ) :=
          Finset.sum_congr rfl (fun β _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
      _ ≤ ∑ β : Fin D → Bool, (∏ d, (hi' d (β d) : ℝ)) * U_b :=
          Finset.sum_le_sum (fun β _ => mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_sum] using (hW_bds (wVec β)).2) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
      _ = (2 : ℝ) * ((f + 1 : ℕ) : ℝ) ^ (D - 1) * U_b := by rw [← Finset.sum_mul, hhi'_sum]
  calc (cycPairConv Q W_bd v : ℝ) ≤ ((∑ ds : Fin D, cycPairConv Q (W_c ds) v : ℕ) : ℝ) := Nat.cast_le.mpr hbd_le
    _ = ∑ ds : Fin D, (cycPairConv Q (W_c ds) v : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _ : Fin D, (2 : ℝ) * ((f + 1 : ℕ) : ℝ) ^ (D - 1) * U_b := Finset.sum_le_sum (fun ds _ => hcoord ds)
    _ = ((2 : ℕ) * D : ℝ) * ((f + 1 : ℕ) : ℝ) ^ (D - 1) * U_b := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

end

section
set_option autoImplicit false

/-- Establishes exact cardinality, uniform cyclic flatness, single-sided boundary-avoidance carry
uniqueness, and the 96 (f + 1)^47 boundary-filler pair count bound for the 48-digit class-buffered
twisted filler-lift block D₀. -/
theorem classBufferedBlock48_props :
    ∀ (p : ℕ), Nat.Prime p → ∀ (f : ℕ), (2 : ℕ) ≤ f → ∀ (m : Fin 16 →
      ℕ), (∀ (i : Fin 16), (2 : ℕ) ≤ m i) → ∀ (F : ∀ (i : Fin 16), Fin (m i) →
      Set (Prod (ZMod p) (ZMod p))), (∀ (i : Fin 16), ∀ (s₁ : Fin (m i)), ∀ (s₂ : Fin (m i)), s₁ ≠ s₂ →
      ∀ (q₀ : Prod (ZMod p) (ZMod p)), ¬ (q₀ ∈ F i s₁ ∧ q₀ ∈ F i s₂)) → ∀ (L : Fin 16 → ℝ),
      ∀ (U_b : Fin 16 → ℝ), (∀ (i : Fin 16), (0 : ℝ) ≤ L i ∧ (∀ (a : ZMod p), ∀ (b₀ : ZMod p),
      ∀ (h : ZMod (m i)), L i ≤ ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ F i (Prod.fst st) ∧ Prod.snd r ∈ F i (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ∧
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ F i (Prod.fst st) ∧ Prod.snd r ∈ F i (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ U_b i)) → ∀ (U : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → (Fin 16 → Prod (ZMod p) (ZMod p))), Function.Bijective U →
      (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 →
      Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (t : Fin 16),
      Fin.val t < Fin.val i → x t = y t) → f_tr i x = f_tr i y) →
      ∀ (q_vec : ℕ), q_vec = (p * f) ^ (32 : ℕ) → ∀ (q_cls : ℕ), q_cls =
      Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) →
      ∀ (q : ℕ), q = q_vec * q_cls → ∀ (P_cls : Fin 16 → ℕ), (∀ (i : Fin 16), P_cls i =
      Finset.prod (Finset.filter (fun (t : Fin 16) => Fin.val t < Fin.val i) (Finset.univ : Finset
      (Fin 16))) (fun (t : Fin 16) => m t * f)) → ∀ (u_dec : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (x : ℕ), ∀ (i : Fin 16), u_dec x i =
      Prod.mk (((x / (p * f) ^ ((2 : ℕ) * Fin.val i)) % p : ℕ) : ZMod p) (((x / (p * f) ^
      ((2 : ℕ) * Fin.val i + (1 : ℕ))) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (x : ℕ),
      ∀ (r : Fin 32), j_vec x r = ((x / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (j_cls : ℕ → Fin 16 →
      ℕ), (∀ (x : ℕ), ∀ (i : Fin 16), j_cls x i = ((x / (q_vec * P_cls i)) % (m i * f)) / (m i)) →
      ∀ (D₀ : Set ℕ), (∀ (x : ℕ), x ∈ D₀ ↔ x < q ∧ (∃ (σ : ∀ (i : Fin 16), Fin (m i)), (∀ (i : Fin 16),
      Fin.val (σ i) = (x / (q_vec * P_cls i)) % (m i)) ∧ (∀ (i : Fin 16),
      (U (u_dec x)) i - f_tr i (U (u_dec x)) ∈ F i (σ i)))) →
      Set.ncard D₀ = f ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      Finset.sum (Finset.univ : Finset (Fin (m i))) (fun (s : Fin (m i)) => Set.ncard (F i s))) ∧
      (∀ (v : ℕ), v < q → ((f - (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset
      (Fin 16)) L ≤ (cycConv q D₀ D₀ v : ℝ) ∧ (cycConv q D₀ D₀ v : ℝ) ≤
      ((f + (1 : ℕ) : ℕ) : ℝ) ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) U_b) ∧
      (∀ (v : ℕ), v < q → ∀ (x₀ : ℕ), x₀ < q → ∀ (y₀ : ℕ), y₀ < q → ∀ (η : ℕ), η ≤ (1 : ℕ) →
      x₀ + y₀ = v + η * q → (∀ (r : Fin 32), (j_vec x₀ r < j_vec v r →
      (x₀ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₀ % (p * f) ^ (Fin.val r + (1 : ℕ))) / (p * f) ^
      (Fin.val r + (1 : ℕ)) = (0 : ℕ)) ∧ (j_vec v r < j_vec x₀ r →
      (x₀ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₀ % (p * f) ^ (Fin.val r + (1 : ℕ))) / (p * f) ^
      (Fin.val r + (1 : ℕ)) = (1 : ℕ))) ∧ (∀ (i : Fin 16), (j_cls x₀ i < j_cls v i →
      (x₀ % (q_vec * (P_cls i * (m i * f))) + y₀ % (q_vec * (P_cls i * (m i * f)))) / (q_vec *
      (P_cls i * (m i * f))) = (0 : ℕ)) ∧ (j_cls v i < j_cls x₀ i →
      (x₀ % (q_vec * (P_cls i * (m i * f))) + y₀ % (q_vec * (P_cls i * (m i * f)))) / (q_vec *
      (P_cls i * (m i * f))) = (1 : ℕ)))) ∧ (∀ (v : ℕ), v < q → ∀ (x₁ : ℕ), x₁ < q →
      ∀ (y₁ : ℕ), y₁ < q → ∀ (η₁ : ℕ), η₁ ≤ (1 : ℕ) → ∀ (x₂ : ℕ), x₂ < q → ∀ (y₂ : ℕ), y₂ < q →
      ∀ (η₂ : ℕ), η₂ ≤ (1 : ℕ) → x₁ + y₁ = v + η₁ * q → x₂ + y₂ = v + η₂ * q →
      (∀ (r : Fin 32), j_vec x₁ r = j_vec x₂ r ∧ j_vec x₁ r ≠ j_vec v r) →
      (∀ (i : Fin 16), j_cls x₁ i = j_cls x₂ i ∧ j_cls x₁ i ≠ j_cls v i) → η₁ = η₂ ∧
      (∀ (r : Fin 32), (x₁ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₁ % (p * f) ^ (Fin.val r + (1 : ℕ))) /
      (p * f) ^ (Fin.val r + (1 : ℕ)) = (x₂ % (p * f) ^ (Fin.val r + (1 : ℕ)) + y₂ % (p * f) ^
      (Fin.val r + (1 : ℕ))) / (p * f) ^ (Fin.val r + (1 : ℕ))) ∧
      (∀ (i : Fin 16), (x₁ % (q_vec * (P_cls i * (m i * f))) + y₁ % (q_vec * (P_cls i * (m i * f)))) /
      (q_vec * (P_cls i * (m i * f))) = (x₂ % (q_vec * (P_cls i * (m i * f))) + y₂ % (q_vec * (P_cls i *
      (m i * f)))) / (q_vec * (P_cls i * (m i * f)))) ∧ u_dec x₁ + u_dec y₁ = u_dec x₂ + u_dec y₂ ∧
      (∀ (i : Fin 16), (((x₁ / (q_vec * P_cls i)) % (m i) + (y₁ / (q_vec * P_cls i)) % (m i) : ℕ) : ZMod
      (m i)) = (((x₂ / (q_vec * P_cls i)) % (m i) + (y₂ / (q_vec * P_cls i)) % (m i) : ℕ) : ZMod
      (m i)))) ∧ (∀ (v : ℕ), v < q → (cycPairConv q (fun (xy : Prod ℕ ℕ) =>
      indicatorOne D₀ (Prod.fst xy) * indicatorOne D₀ (Prod.snd xy) * Set.indicator (Set.ofPred (fun
      (ab : Prod ℕ ℕ) => (∃ (r : Fin 32), j_vec (Prod.fst ab) r = j_vec v r) ∨
      (∃ (i : Fin 16), j_cls (Prod.fst ab) i = j_cls v i))) (Function.const (Prod ℕ ℕ)
      (1 : ℕ)) xy) v : ℝ) ≤ (96 : ℝ) * ((f + (1 : ℕ) : ℕ) : ℝ) ^ (47 : ℕ) * Finset.prod
      (Finset.univ : Finset (Fin 16)) U_b) :=
  by
  classical
  intro p hp f hf m hm F hF_disj L U_b hF_flat U hU_bij hU_add f_tr hf_tr q_vec hq_vec q_cls hq_cls q hq P_cls hP_cls u_dec hu_dec j_vec hj_vec j_cls hj_cls D₀ hD₀
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  let m_pred : Fin 16 → ℕ := fun i => m i - 1
  have hm_eq : ∀ i, m_pred i + 1 = m i := fun i => by have := hm i; dsimp only [m_pred]; omega
  let M_pred : Fin 48 → ℕ := fun d => if h : d.val < 32 then p' else m_pred ⟨d.val - 32, by omega⟩
  let B : Fin 48 → ℕ := fun d => (M_pred d + 1) * f
  let mv := mrModVec 48 M_pred f
  let V := Fin 16 → ZMod (p' + 1) × ZMod (p' + 1); let T := ∀ d : Fin 48, ZMod (M_pred d + 1)
  have hM_vec : ∀ r : Fin 32, M_pred ⟨r.val, by omega⟩ + 1 = p' + 1 := fun r => by dsimp only [M_pred]; simp only [r.isLt, ↓reduceDIte]
  have hM_cls : ∀ i : Fin 16, M_pred ⟨32 + i.val, by omega⟩ + 1 = m i := fun i => by
    have hn : ¬(32 + i.val < 32) := by omega
    dsimp only [M_pred]; simp only [hn, ↓reduceDIte]; rw [show (⟨32 + i.val - 32, by omega⟩ : Fin 16) = i from Fin.ext (by dsimp; omega), hm_eq i]
  have hB_vec : ∀ r : Fin 32, B ⟨r.val, by omega⟩ = (p' + 1) * f := fun r => by dsimp only [B]; rw [hM_vec r]
  have hB_cls : ∀ i : Fin 16, B ⟨32 + i.val, by omega⟩ = m i * f := fun i => by dsimp only [B]; rw [hM_cls i]
  have hplace_vec : ∀ k ≤ 32, mrPlace 48 B k = ((p' + 1) * f) ^ k := fun k hk => by
    induction k with
    | zero => rw [pow_zero]; exact (mrPlace_props 48 B).1
    | succ k' ih =>
      have hst := (mrPlace_props 48 B).2.1 ⟨k', by omega⟩
      change mrPlace 48 B (k' + 1) = mrPlace 48 B k' * B ⟨k', by omega⟩ at hst
      rw [hst, ih (by omega), hB_vec ⟨k', by omega⟩, pow_succ]
  have hplace_cls : ∀ k ≤ 16, mrPlace 48 B (32 + k) = q_vec * (Finset.univ.filter (fun t : Fin 16 => t.val < k)).prod (fun t => m t * f) := fun k hk => by
    induction k with
    | zero =>
      rw [add_zero, hplace_vec 32 (le_refl _), ← hq_vec, show Finset.univ.filter (fun t : Fin 16 => t.val < 0) = ∅ by ext; simp, Finset.prod_empty, mul_one]
    | succ k' ih =>
      let i : Fin 16 := ⟨k', by omega⟩
      have hst := (mrPlace_props 48 B).2.1 ⟨32 + k', by omega⟩
      change mrPlace 48 B (32 + k' + 1) = mrPlace 48 B (32 + k') * B ⟨32 + k', by omega⟩ at hst
      have hset : Finset.univ.filter (fun t : Fin 16 => t.val < k' + 1) = insert i (Finset.univ.filter (fun t : Fin 16 => t.val < k')) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]; omega
      rw [show 32 + (k' + 1) = 32 + k' + 1 by omega, hst, ih (by omega), hB_cls i, hset, Finset.prod_insert (by simp [i])]; ring
  have hplace_q : mrPlace 48 B 48 = q := by
    have h1 := hplace_cls 16 (le_refl 16); rw [show Finset.univ.filter (fun t : Fin 16 => t.val < 16) = Finset.univ by ext; simp] at h1
    rw [hq, hq_cls]; exact h1
  have hplace_Pcls : ∀ i : Fin 16, mrPlace 48 B (32 + i.val) = q_vec * P_cls i := fun i => by rw [hplace_cls i.val (Nat.le_of_lt i.isLt), hP_cls i]
  have hplace_Pcls_succ : ∀ i : Fin 16, mrPlace 48 B (32 + i.val + 1) = q_vec * (P_cls i * (m i * f)) := fun i => by
    have hst := (mrPlace_props 48 B).2.1 ⟨32 + i.val, by omega⟩
    change mrPlace 48 B (32 + i.val + 1) = mrPlace 48 B (32 + i.val) * B ⟨32 + i.val, by omega⟩ at hst
    rw [hst, hplace_Pcls i, hB_cls i, mul_assoc]
  let S : (∀ i : Fin 16, Fin (m i)) → Set V := fun σ => Set.ofPred (fun v => ∀ i, (U v) i - f_tr i (U v) ∈ F i (σ i))
  have htw := prefixTwisted_modular_props 16 p' m (fun i => by have := hm i; omega) F hF_disj L U_b
    (fun i => ⟨(hF_flat i).1, fun a b₀ h => (hF_flat i).2 a b₀ h⟩) U hU_bij hU_add f_tr hf_tr S (fun _ _ => Iff.rfl)
  have : ∀ i : Fin 16, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  have hzm_add : ∀ {n₁ n₂ : ℕ} [NeZero n₁] (h : n₁ = n₂) (x y : ZMod n₁), (((x + y).val : ℕ) : ZMod n₂) = ((x.val : ℕ) : ZMod n₂) + ((y.val : ℕ) : ZMod n₂) := by
    intro _ _ _ h _ _; subst h; simp only [ZMod.natCast_zmod_val]
  have hzm_nat : ∀ {n₁ n₂ : ℕ} [NeZero n₁] (h : n₁ = n₂) (k : ℕ), (((k : ZMod n₁).val : ℕ) : ZMod n₂) = (k : ZMod n₂) := by
    intro _ _ _ h _; subst h; exact ZMod.natCast_zmod_val _
  have hzm_val : ∀ {n₁ n₂ : ℕ} [NeZero n₁] (h : n₁ = n₂) (z : ZMod n₁), ((((z.val : ℕ) : ZMod n₂).val : ℕ) : ZMod n₁) = z := by
    intro _ _ _ h _; subst h; simp only [ZMod.natCast_zmod_val]
  let toV : T → V := fun x i => ((((x ⟨2 * i.val, by omega⟩).val : ℕ) : ZMod (p' + 1)), (((x ⟨2 * i.val + 1, by omega⟩).val : ℕ) : ZMod (p' + 1)))
  let toSig : T → ∀ i : Fin 16, Fin (m i) := fun x i => ⟨(x ⟨32 + i.val, by omega⟩).val, lt_of_lt_of_eq (ZMod.val_lt _) (hM_cls i)⟩
  let toZ : T → ∀ i : Fin 16, ZMod (m i) := fun x i => ((toSig x i).val : ZMod (m i))
  have htoV_add : ∀ x y, toV (x + y) = toV x + toV y := fun x y => funext (fun i =>
    Prod.ext (hzm_add (hM_vec ⟨2 * i.val, by omega⟩) _ _) (hzm_add (hM_vec ⟨2 * i.val + 1, by omega⟩) _ _))
  have htoZ_add : ∀ x y i, toZ (x + y) i = toZ x i + toZ y i := fun x y i => hzm_add (hM_cls i) _ _
  have htoV_mr : ∀ a, toV (mv a) = u_dec a := fun a => funext (fun i => by
    rw [hu_dec a i]; dsimp only [toV, mv, mrModVec]
    have he1 := hM_vec ⟨2 * i.val, by omega⟩; have he2 := hM_vec ⟨2 * i.val + 1, by omega⟩
    have hp1 : mrPlace 48 (fun t => (M_pred t + 1) * f) (2 * i.val) = ((p' + 1) * f) ^ (2 * i.val) := hplace_vec (2 * i.val) (by omega)
    have hp2 : mrPlace 48 (fun t => (M_pred t + 1) * f) (2 * i.val + 1) = ((p' + 1) * f) ^ (2 * i.val + 1) := hplace_vec (2 * i.val + 1) (by omega)
    exact Prod.ext (by rw [hzm_nat he1, hp1, he1]) (by rw [hzm_nat he2, hp2, he2]))
  have htoSig_mr : ∀ a i, (toSig (mv a) i).val = (a / (q_vec * P_cls i)) % m i := fun a i => by
    dsimp only [toSig, mv, mrModVec]
    have hml : (a / (q_vec * P_cls i)) % (M_pred ⟨32 + i.val, by omega⟩ + 1) < M_pred ⟨32 + i.val, by omega⟩ + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hp : mrPlace 48 (fun t => (M_pred t + 1) * f) (32 + i.val) = q_vec * P_cls i := hplace_Pcls i
    change (((a / mrPlace 48 (fun t => (M_pred t + 1) * f) (32 + i.val)) % (M_pred ⟨32 + i.val, by omega⟩ + 1) : ℕ) : ZMod (M_pred ⟨32 + i.val, by omega⟩ + 1)).val = _
    rw [hp, ZMod.val_natCast, Nat.mod_eq_of_lt hml, hM_cls i]
  let fromVS : V × (∀ i : Fin 16, Fin (m i)) → T := fun vs d =>
    if h32 : d.val < 32 then
      if d.val % 2 = 0 then (((vs.1 ⟨d.val / 2, by omega⟩).1.val : ℕ) : ZMod (M_pred d + 1))
      else (((vs.1 ⟨d.val / 2, by omega⟩).2.val : ℕ) : ZMod (M_pred d + 1))
    else (((vs.2 ⟨d.val - 32, by omega⟩).val : ℕ) : ZMod (M_pred d + 1))
  have hequiv_left : ∀ x, fromVS (toV x, toSig x) = x := fun x => funext (fun d => by
    have hzm_d : ∀ {d₁ d₂ : Fin 48} (h : d₁ = d₂) (_ : M_pred d₁ + 1 = p' + 1), ((((x d₁).val : ZMod (p' + 1)).val : ℕ) : ZMod (M_pred d₂ + 1)) = x d₂ := by
      intro _ _ h hm; subst h; exact hzm_val hm _
    have hval_d : ∀ {d₁ d₂ : Fin 48} (h : d₁ = d₂), ((x d₁).val : ZMod (M_pred d₂ + 1)) = x d₂ := by intro _ _ h; subst h; exact ZMod.natCast_zmod_val _
    dsimp only [fromVS]
    by_cases h32 : d.val < 32
    · simp only [h32, ↓reduceDIte]; by_cases hev : d.val % 2 = 0
      · simp only [hev, ↓reduceIte]; exact hzm_d (Fin.ext (by dsimp; omega)) (hM_vec ⟨2 * (d.val / 2), by omega⟩)
      · simp only [hev, ↓reduceIte]; exact hzm_d (Fin.ext (by dsimp; omega)) (hM_vec ⟨2 * (d.val / 2) + 1, by omega⟩)
    · simp only [h32, ↓reduceDIte]; exact hval_d (Fin.ext (by dsimp; omega)))
  have hequiv_right : ∀ vs, (toV (fromVS vs), toSig (fromVS vs)) = vs := fun vs => Prod.ext (funext (fun i => by
    have h32a : 2 * i.val < 32 := by omega
    have h32b : 2 * i.val + 1 < 32 := by omega
    have heva : (2 * i.val) % 2 = 0 := by omega
    have hevb : ¬(2 * i.val + 1) % 2 = 0 := by omega
    have hia : (⟨2 * i.val / 2, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
    have hib : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
    exact Prod.ext (by dsimp only [toV, fromVS]; simp only [h32a, heva, ↓reduceDIte, ↓reduceIte, hia]; exact hzm_val (hM_vec ⟨2 * i.val, by omega⟩).symm _)
      (by dsimp only [toV, fromVS]; simp only [h32b, hevb, ↓reduceDIte, ↓reduceIte, hib]; exact hzm_val (hM_vec ⟨2 * i.val + 1, by omega⟩).symm _)))
    (funext (fun i => Fin.ext (by
      have hn : ¬(32 + i.val < 32) := by omega
      have hidx : (⟨32 + i.val - 32, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
      dsimp only [toSig, fromVS]; simp only [hn, ↓reduceDIte]
      rw [ZMod.val_natCast, hM_cls i, Nat.mod_eq_of_lt (by rw [hidx]; exact (vs.2 i).isLt)]
      exact congrArg (fun k : Fin 16 => (vs.2 k).val) hidx)))
  let eMod : T ≃ V × (∀ i : Fin 16, Fin (m i)) := ⟨fun x => (toV x, toSig x), fromVS, hequiv_left, hequiv_right⟩
  let A : Set T := Set.ofPred (fun x => toV x ∈ S (toSig x))
  have hD₀_eq : D₀ = Set.ofPred (fun a => a < mrPlace 48 B 48 ∧ mv a ∈ A) := Set.ext (fun a => by
    rw [hD₀ a, hplace_q]; simp only [Set.mem_ofPred_eq, A, S]
    refine ⟨fun ⟨hlt, σ, hσ, hm⟩ => ⟨hlt, ?_⟩, fun ⟨hlt, hm⟩ => ⟨hlt, toSig (mv a), fun i => htoSig_mr a i, ?_⟩⟩
    · change ∀ i, U (toV (mv a)) i - f_tr i (U (toV (mv a))) ∈ F i (toSig (mv a) i)
      rw [htoV_mr a, show toSig (mv a) = σ from funext (fun i => Fin.ext ((htoSig_mr a i).trans (hσ i).symm))]; exact hm
    · change ∀ i, U (toV (mv a)) i - f_tr i (U (toV (mv a))) ∈ F i (toSig (mv a) i) at hm
      rw [← htoV_mr a]; exact hm)
  have hcardD₀ : Set.ncard D₀ = f ^ 48 * ∏ i : Fin 16, ∑ s : Fin (m i), Set.ncard (F i s) := by
    rw [hD₀_eq, mixedRadixFiller_lift_ncard 48 M_pred f hf A, Set.ncard_eq_toFinset_card A (Set.toFinite A)]
    have hfib_eq : ∀ σ, ((Set.toFinite A).toFinset.filter (fun x => toSig x = σ)).card = Set.ncard (S σ) := fun σ => by
      rw [Set.ncard_eq_toFinset_card (S σ) (Set.toFinite (S σ))]
      apply Finset.card_bij (fun x _ => toV x)
      · intro x hx; have hxf := Finset.mem_filter.mp hx; have hxA : toV x ∈ S (toSig x) := (Set.toFinite A).mem_toFinset.mp hxf.1
        rw [hxf.2] at hxA; exact (Set.toFinite (S σ)).mem_toFinset.mpr hxA
      · intro x₁ h₁ x₂ h₂ heq; exact eMod.injective (Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
      · intro v hv; have hxv : toV (fromVS (v, σ)) = v := congrArg Prod.fst (hequiv_right (v, σ)); have hxs : toSig (fromVS (v, σ)) = σ := congrArg Prod.snd (hequiv_right (v, σ))
        refine ⟨fromVS (v, σ), Finset.mem_filter.mpr ⟨(Set.toFinite A).mem_toFinset.mpr ?_, hxs⟩, hxv⟩
        change toV (fromVS (v, σ)) ∈ S (toSig (fromVS (v, σ))); rw [hxv, hxs]; exact (Set.toFinite (S σ)).mem_toFinset.mp hv
    rw [Finset.card_eq_sum_card_fiberwise (f := toSig) (fun _ _ => Finset.mem_univ _),
        Finset.sum_congr rfl (fun σ _ => hfib_eq σ), Finset.sum_congr rfl (fun σ _ => htw.1 σ), (Fintype.prod_sum (fun i s => Set.ncard (F i s))).symm]
  let W : T × T → ℕ := fun xy => Set.indicator A (Function.const _ 1) xy.1 * Set.indicator A (Function.const _ 1) xy.2
  have hW_conv : ∀ w, ∑ x, W (x, w - x) = vecClassRepSum 16 p' m S (toV w) (toZ w) := fun w => by
    rw [show ∑ x, W (x, w - x) = (Finset.univ.filter (fun x => x ∈ A ∧ w - x ∈ A)).card by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; dsimp only [W]
      by_cases hx : x ∈ A <;> by_cases hy : w - x ∈ A <;> simp [hx, hy]]
    unfold vecClassRepSum
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (toSig x, toSig (w - x)))
      (t := Finset.univ.filter (fun στ : (∀ i, Fin (m i)) × (∀ i, Fin (m i)) => ∀ i, (((στ.1 i).val + (στ.2 i).val : ℕ) : ZMod (m i)) = toZ w i))
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by have := htoZ_add x (w - x) i; rw [add_sub_cancel] at this; dsimp only [toZ] at this; push_cast; exact this.symm⟩)]
    apply Finset.sum_congr rfl; intro στ hστ; have hστ_eq := (Finset.mem_filter.mp hστ).2
    let Rs : Set (V × V) := Set.ofPred (fun r => r.1 ∈ S στ.1 ∧ r.2 ∈ S στ.2 ∧ r.1 + r.2 = toV w)
    rw [Set.ncard_eq_toFinset_card Rs (Set.toFinite Rs)]
    apply Finset.card_bij (fun x _ => (toV x, toV (w - x)))
    · intro x hx; have hxf := Finset.mem_filter.mp hx; have hxA : toV x ∈ S (toSig x) ∧ toV (w - x) ∈ S (toSig (w - x)) := (Finset.mem_filter.mp hxf.1).2
      have hs1 : toSig x = στ.1 := congrArg Prod.fst hxf.2; have hs2 : toSig (w - x) = στ.2 := congrArg Prod.snd hxf.2
      exact (Set.toFinite Rs).mem_toFinset.mpr ⟨hs1 ▸ hxA.1, hs2 ▸ hxA.2, by rw [← htoV_add, add_sub_cancel]⟩
    · intro x₁ h₁ x₂ h₂ heq
      have hv : toV x₁ = toV x₂ := congrArg Prod.fst heq
      have hs1 : toSig x₁ = toSig x₂ := (congrArg Prod.fst (Finset.mem_filter.mp h₁).2).trans (congrArg Prod.fst (Finset.mem_filter.mp h₂).2).symm
      exact eMod.injective (show eMod x₁ = eMod x₂ from Prod.ext hv hs1)
    · intro r hr; have hr' := (Set.toFinite Rs).mem_toFinset.mp hr; let x := fromVS (r.1, στ.1)
      have hxv : toV x = r.1 := congrArg Prod.fst (hequiv_right (r.1, στ.1)); have hxs : toSig x = στ.1 := congrArg Prod.snd (hequiv_right (r.1, στ.1))
      have hyv : toV (w - x) = r.2 := add_left_cancel (by
        have h1 : toV x + toV (w - x) = toV w := by rw [← htoV_add, add_sub_cancel]
        rwa [hxv, ← hr'.2.2] at h1)
      have hys : toSig (w - x) = στ.2 := funext (fun i => by
        have hs := htoZ_add x (w - x) i; rw [add_sub_cancel] at hs; dsimp only [toZ] at hs; rw [hxs] at hs
        have hg := hστ_eq i; push_cast at hg
        have hv := (ZMod.natCast_eq_natCast_iff' _ _ (m i)).mp (add_left_cancel (a := ((στ.1 i).val : ZMod (m i))) (hs.symm.trans hg.symm))
        rw [Nat.mod_eq_of_lt (toSig (w - x) i).isLt, Nat.mod_eq_of_lt (στ.2 i).isLt] at hv; exact Fin.ext hv)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hxs hys⟩, Prod.ext hxv hyv⟩
      · change toV x ∈ S (toSig x); rw [hxv, hxs]; exact hr'.1
      · change toV (w - x) ∈ S (toSig (w - x)); rw [hyv, hys]; exact hr'.2.1
  have hW_bds : ∀ w, (∏ i, L i) ≤ ((∑ x, W (x, w - x) : ℕ) : ℝ) ∧ ((∑ x, W (x, w - x) : ℕ) : ℝ) ≤ ∏ i, U_b i := fun w => by rw [hW_conv w]; exact htw.2.2 (toV w) (toZ w)
  have hL_prod : (0 : ℝ) ≤ ∏ i, L i := Finset.prod_nonneg (fun i _ => (hF_flat i).1)
  let LtQ := Set.ofPred (· < mrPlace 48 B 48)
  have hWlift_eq : ∀ xy : ℕ × ℕ, indicatorOne D₀ xy.1 * indicatorOne D₀ xy.2 = indicatorOne LtQ xy.1 * indicatorOne LtQ xy.2 * W (mv xy.1, mv xy.2) := by
    have h1 : ∀ a, indicatorOne D₀ a = indicatorOne LtQ a * Set.indicator A (Function.const _ 1) (mv a) := fun a => by
      rw [hD₀_eq]; dsimp only [indicatorOne, LtQ]
      by_cases ha1 : a < mrPlace 48 B 48 <;> by_cases ha2 : mv a ∈ A <;> simp [ha1, ha2]
    intro xy; rw [h1 xy.1, h1 xy.2]; dsimp only [W]; ring
  let j_dig : ℕ → Fin 48 → ℕ := fun x d => ((x / mrPlace 48 B d.val) % B d) / (M_pred d + 1)
  have hj_vec_eq : ∀ x (r : Fin 32), j_vec x r = j_dig x ⟨r.val, by omega⟩ := fun x r => by rw [hj_vec x r]; dsimp only [j_dig]; rw [hplace_vec r.val (Nat.le_of_lt r.isLt), hB_vec r, hM_vec r]
  have hj_cls_eq : ∀ x (i : Fin 16), j_cls x i = j_dig x ⟨32 + i.val, by omega⟩ := fun x i => by rw [hj_cls x i]; dsimp only [j_dig]; rw [hplace_Pcls i, hB_cls i, hM_cls i]
  have hsingle := mixedRadixFiller_singleSided_carry_unique 48 M_pred f hf B (fun _ => rfl) j_dig (fun _ _ => rfl)
  refine ⟨hcardD₀, fun v hv => ?_, fun v hv x₀ hx₀ y₀ hy₀ η hη hsum => ?_, fun v hv x₁ hx₁ y₁ hy₁ η₁ hη₁ x₂ hx₂ y₂ hy₂ η₂ hη₂ hsum₁ hsum₂ hvec_av hcls_av => ?_, fun v hv => ?_⟩
  · have hb := mixedRadixFiller_cycPairConv_and_boundary_bounds 48 (by omega) M_pred f hf W (∏ i, L i) hL_prod (∏ i, U_b i) hW_bds v (hplace_q.symm ▸ hv)
    have hceq : cycConv q D₀ D₀ v = cycPairConv (mrPlace 48 B 48) (fun xy => indicatorOne LtQ xy.1 * indicatorOne LtQ xy.2 * W (mv xy.1, mv xy.2)) v := by
      conv_lhs => rw [← hplace_q]
      unfold cycConv cycPairConv sumConv pairConv
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun xy _ => hWlift_eq xy)) (Finset.sum_congr rfl (fun xy _ => hWlift_eq xy))
    rw [hceq]; exact ⟨hb.1, hb.2.1⟩
  · have hrule := hsingle.1 v (hplace_q.symm ▸ hv) x₀ (hplace_q.symm ▸ hx₀) y₀ (hplace_q.symm ▸ hy₀) η hη (hplace_q.symm ▸ hsum)
    exact ⟨fun r => by have hr := hrule ⟨r.val, by omega⟩; rw [hplace_vec (r.val + 1) r.isLt] at hr; rw [hj_vec_eq, hj_vec_eq]; exact hr,
      fun i => by have hi := hrule ⟨32 + i.val, by omega⟩; rw [hplace_Pcls_succ i] at hi; rw [hj_cls_eq, hj_cls_eq]; exact hi⟩
  · have hav : ∀ d : Fin 48, j_dig x₁ d = j_dig x₂ d ∧ j_dig x₁ d ≠ j_dig v d := fun d => by
      by_cases h32 : d.val < 32
      · have hr := hvec_av ⟨d.val, h32⟩; rwa [hj_vec_eq, hj_vec_eq, hj_vec_eq] at hr
      · let i : Fin 16 := ⟨d.val - 32, by omega⟩; have hi := hcls_av i; rw [hj_cls_eq, hj_cls_eq, hj_cls_eq] at hi
        rwa [show (⟨32 + i.val, by omega⟩ : Fin 48) = d from Fin.ext (by dsimp only [i]; omega)] at hi
    have hu := hsingle.2 v (hplace_q.symm ▸ hv) x₁ (hplace_q.symm ▸ hx₁) y₁ (hplace_q.symm ▸ hy₁) η₁ hη₁
      x₂ (hplace_q.symm ▸ hx₂) y₂ (hplace_q.symm ▸ hy₂) η₂ hη₂ (hplace_q.symm ▸ hsum₁) (hplace_q.symm ▸ hsum₂) hav
    refine ⟨hu.1, fun r => by have := hu.2.1 ⟨r.val, by omega⟩; rwa [hplace_vec (r.val + 1) r.isLt] at this,
      fun i => by have := hu.2.1 ⟨32 + i.val, by omega⟩; rwa [hplace_Pcls_succ i] at this,
      by rw [← htoV_mr x₁, ← htoV_mr y₁, ← htoV_mr x₂, ← htoV_mr y₂, ← htoV_add, ← htoV_add]; exact congrArg toV (funext hu.2.2), fun i => ?_⟩
    have h1 := htoZ_add (mv x₁) (mv y₁) i; have h2 := htoZ_add (mv x₂) (mv y₂) i
    rw [show mv x₁ + mv y₁ = mv x₂ + mv y₂ from funext hu.2.2] at h1
    have hz := h1.symm.trans h2; dsimp only [toZ] at hz; rw [htoSig_mr, htoSig_mr, htoSig_mr, htoSig_mr] at hz; push_cast; exact hz
  · have hb := (mixedRadixFiller_cycPairConv_and_boundary_bounds 48 (by omega) M_pred f hf W (∏ i, L i) hL_prod (∏ i, U_b i) hW_bds v (hplace_q.symm ▸ hv)).2.2
    let BdS : Set (ℕ × ℕ) := Set.ofPred (fun ab => (∃ r : Fin 32, j_vec ab.1 r = j_vec v r) ∨ (∃ i : Fin 16, j_cls ab.1 i = j_cls v i))
    let BdD : Set (ℕ × ℕ) := Set.ofPred (fun ab => ∃ d : Fin 48, j_dig ab.1 d = j_dig v d)
    have hset : BdS = BdD := Set.ext (fun ab =>
      ⟨fun h => h.elim (fun ⟨r, hr⟩ => ⟨⟨r.val, by omega⟩, by rwa [← hj_vec_eq, ← hj_vec_eq]⟩) (fun ⟨i, hi⟩ => ⟨⟨32 + i.val, by omega⟩, by rwa [← hj_cls_eq, ← hj_cls_eq]⟩),
       fun ⟨d, hd⟩ => if h32 : d.val < 32 then Or.inl ⟨⟨d.val, h32⟩, by rw [hj_vec_eq, hj_vec_eq]; exact hd⟩
        else Or.inr ⟨⟨d.val - 32, by omega⟩, by rw [hj_cls_eq, hj_cls_eq]; rwa [show (⟨32 + (d.val - 32), by omega⟩ : Fin 48) = d from Fin.ext (by dsimp; omega)]⟩⟩)
    have hbd_eq : cycPairConv q (fun xy => indicatorOne D₀ xy.1 * indicatorOne D₀ xy.2 * Set.indicator BdS (Function.const _ 1) xy) v =
        cycPairConv (mrPlace 48 B 48) (fun xy => indicatorOne LtQ xy.1 * indicatorOne LtQ xy.2 * Set.indicator BdD (Function.const _ 1) xy * W (mv xy.1, mv xy.2)) v := by
      conv_lhs => rw [← hplace_q]
      unfold cycPairConv pairConv
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun xy _ => by rw [hWlift_eq xy, hset]; exact mul_right_comm _ _ _))
        (Finset.sum_congr rfl (fun xy _ => by rw [hWlift_eq xy, hset]; exact mul_right_comm _ _ _))
    change (cycPairConv q (fun xy => indicatorOne D₀ xy.1 * indicatorOne D₀ xy.2 * Set.indicator BdS (Function.const _ 1) xy) v : ℝ) ≤ _
    rw [hbd_eq]; simpa only [show (48 : ℕ) - 1 = 47 from rfl, show ((2 : ℕ) * (48 : ℕ) : ℝ) = (96 : ℝ) from by norm_num] using hb

end

end Erdos66
