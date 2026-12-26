module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace Erdos66
open Filter
open Real (log)

/-- The limsup on the logarithmic scale, clipped below at zero and possibly infinite. -/
noncomputable def logPeak (f : ℕ → ℝ) : ENNReal :=
  limsup (fun n : ℕ => ENNReal.ofReal (f n / Real.log n)) atTop

private theorem ofReal_div_le_add {a b c d : ℝ} (hd : 0 ≤ d) (h : a ≤ b + c) :
    ENNReal.ofReal (a / d) ≤ ENNReal.ofReal (b / d) + ENNReal.ofReal (c / d) := by
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h hd)).trans ?_
  rw [add_div]
  exact ENNReal.ofReal_add_le

/-- A sublogarithmic error does not contribute to the peak bound. -/
theorem logPeak_le_double {f g e : ℕ → ℝ}
    (he : Tendsto (fun n => e n / Real.log n) atTop (nhds 0))
    (h : ∀ n, f n ≤ 2 * g n + e n) : logPeak f ≤ 2 * logPeak g := by
  let G (n : ℕ) := 2 * ENNReal.ofReal (g n / log n)
  let E (n : ℕ) := ENNReal.ofReal (e n / log n)
  have he' : Tendsto E atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal he
  calc
    logPeak f ≤ limsup (G + E) atTop := by
      refine limsup_le_limsup ?_ isCobounded_le_of_bot isBounded_le_of_top
      exact Eventually.of_forall fun n => by
        simpa only [G, E, Pi.add_apply, mul_div_assoc,
          ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using
          ofReal_div_le_add (Real.log_natCast_nonneg n) (h n)
    _ = limsup G atTop := ENNReal.limsup_add_of_right_tendsto_zero he' G
    _ = 2 * logPeak g := ENNReal.limsup_const_mul_of_ne_top ENNReal.ofNat_ne_top

/-- For nonnegative sequences a zero peak is equivalent to convergence to zero. -/
theorem logPeak_eq_zero_iff {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n) :
    logPeak f = 0 ↔ Tendsto (fun n => f n / Real.log n) atTop (nhds 0) := by
  constructor
  · intro h
    have hu : Tendsto (fun n => ENNReal.ofReal (f n / log n)) atTop (nhds 0) :=
      tendsto_of_le_liminf_of_limsup_le zero_le h.le
    simpa only [ENNReal.toReal_zero] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu).congr
        (fun n => ENNReal.toReal_ofReal (div_nonneg (hn n) (Real.log_natCast_nonneg n)))
  · intro h
    simpa only [logPeak, ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal h).limsup_eq

/-- Spikes at doubled indices transfer twice the peak, including an infinite peak. -/
theorem double_logPeak_le_of_spikes {f g : ℕ → ℝ} {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (hs : Tendsto (fun k => ENNReal.ofReal (f (v k) / Real.log (v k))) atTop (nhds (logPeak f)))
    (h : ∀ k, 2 * f (v k) ≤ g (2 * v k) + 1) : 2 * logPeak f ≤ logPeak g := by
  let d (k : ℕ) := log (2 * v k : ℕ)
  have hv2 : Tendsto (fun k => 2 * v k) atTop atTop := tendsto_atTop_mono (fun _ => by omega) hv
  have hdTop : Tendsto d atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hv2)
  have hd (k : ℕ) : 0 ≤ d k := Real.log_natCast_nonneg _
  have hr : Tendsto (fun k => log (v k) / d k) atTop (nhds 1) := by
    have ht : Tendsto (fun k => 1 - log 2 / d k) atTop (nhds 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hdTop.const_div_atTop (log 2))
    refine ht.congr' ?_
    filter_upwards [hv.eventually_ge_atTop (1 : ℕ)] with k hk
    have hd0 : d k ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < 2 * v k by omega))).ne'
    have hlog : d k = log 2 + log (v k) := by
      simp only [d, Nat.cast_mul, Nat.cast_ofNat]
      exact Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [← div_self hd0, ← sub_div, hlog, add_sub_cancel_left]
  have hr' : Tendsto (fun k => ENNReal.ofReal (log (v k) / d k)) atTop (nhds 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hr
  have hscaled : Tendsto (fun k => ENNReal.ofReal (f (v k) / d k)) atTop (nhds (logPeak f)) := by
    have hp := ENNReal.Tendsto.mul hs (.inr ENNReal.one_ne_top) hr' (.inl one_ne_zero)
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [hv.eventually_ge_atTop (2 : ℕ)] with k hk
    have hl : log (v k) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < v k by omega))).ne'
    rw [← ENNReal.ofReal_mul' (div_nonneg (Real.log_natCast_nonneg _) (hd k)),
      ← mul_div_assoc, div_mul_cancel₀ _ hl]
  let G (k : ℕ) := ENNReal.ofReal (g (2 * v k) / d k)
  let E (k : ℕ) := ENNReal.ofReal (1 / d k)
  have he : Tendsto E atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hdTop.const_div_atTop 1)
  calc
    2 * logPeak f = limsup (fun k => 2 * ENNReal.ofReal (f (v k) / d k)) atTop := by
      rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofNat_ne_top, hscaled.limsup_eq]
    _ ≤ limsup (G + E) atTop := by
      refine limsup_le_limsup ?_ isCobounded_le_of_bot isBounded_le_of_top
      exact Eventually.of_forall fun k => by
        simpa only [G, E, Pi.add_apply, mul_div_assoc,
          ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using
          ofReal_div_le_add (hd k) (h k)
    _ = limsup G atTop := ENNReal.limsup_add_of_right_tendsto_zero he G
    _ ≤ logPeak g := hv2.limsup_comp_le_limsup (u := fun n => ENNReal.ofReal (g n / log n))

end Erdos66
