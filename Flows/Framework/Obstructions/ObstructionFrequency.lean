module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Ring

/-! # Simultaneous returns of the strip phases -/

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section

variable {ι : Type*}

/-- Unit modulus of a strip phase. -/
theorem phase_norm (b d : ℝ) : ‖Complex.exp (-(b : ℂ) * Complex.I * d)‖ = 1 := by
  rw [show -(b : ℂ) * Complex.I * d = ↑(-b*d) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Common return frequencies.
Use the compact product of the unit circles. The differences of two
subsequences of one convergent subsequence can be chosen to diverge. -/
theorem return_frequencies [Countable ι] (d : ι → ℝ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      ∀ i, Tendsto (fun n => Complex.exp (-(b n : ℂ) * Complex.I * d i)) atTop (𝓝 1) := by
  let f := fun (n : ℕ) (i : ι) => Complex.exp (-((n : ℝ) : ℂ) * Complex.I * d i)
  have hc : IsCompact (univ.pi (fun _ : ι => sphere (0 : ℂ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  obtain ⟨g,hg,φ,hφ,ht⟩ := hc.tendsto_subseq (x := f) fun n i _ => by
    rw [mem_sphere,dist_zero_right]
    exact phase_norm _ _
  let k := fun n => φ n + n
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  let b := fun n => (φ (k n) : ℝ) - φ n
  refine ⟨b,tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop,?_⟩
  · intro n
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact_mod_cast (hφ.id_le (k n) : φ n + n ≤ φ (k n))
  intro i
  have hn : g i ≠ 0 := by
    have hi := hg i (mem_univ i)
    rw [mem_sphere,dist_zero_right] at hi
    exact norm_pos_iff.mp (hi.symm ▸ zero_lt_one)
  have hi := tendsto_pi_nhds.mp ht i
  have he := (hi.comp hk).div hi hn
  rw [div_self hn] at he
  refine he.congr' (.of_forall fun n => ?_)
  change f (φ (k n)) i / f (φ n) i = _
  simp only [f,b]
  rw [← Complex.exp_sub,Complex.ofReal_sub]
  congr 1
  ring

variable {d p : ι → ℝ} {a : ℝ} {z : ℂ}

/-- Exponential majorant.
Only the perturbation affects the modulus. -/
theorem multiplier_bound {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (b : ℝ) (hz : ‖z‖ ≤ a) :
    ‖Complex.exp (-(↑b * Complex.I + z) * t) - 1‖ * q ≤
      2 * (q * Real.exp (a*t)) := by
  have h := Complex.norm_exp_le_exp_norm (-z * t)
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at h
  have he := h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz ht))
  have ha := (norm_nonneg z).trans hz
  have ho := Real.one_le_exp_iff.mpr (mul_nonneg ha ht)
  rw [show -(↑b * Complex.I + z) * t = -(b : ℂ) * Complex.I * t + -z * t by ring,
    Complex.exp_add]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hq).trans ?_
  rw [norm_mul,phase_norm,norm_one,one_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add he ho) hq).trans_eq (by ring)

/-- Summability on the closed parameter disk. -/
theorem summable_multipliers (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable (fun i => p i * Real.exp (a*d i))) (b : ℝ) (hz : ‖z‖ ≤ a) :
    Summable (fun i => ‖Complex.exp (-(↑b * Complex.I + z) * d i) - 1‖ * p i) :=
  (hs.mul_left 2).of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (hp i))
    (fun i => multiplier_bound (hd i) (hp i) b hz)

/-- Joint convergence of weighted deviations.
The exponential majorant is independent of the return frequency. -/
theorem tendsto_multipliers {b : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 ≤ p i)
    (ha : 0 < a) (hs : Summable (fun i => p i * Real.exp (a*d i)))
    (hb : ∀ i, Tendsto (fun n => Complex.exp (-(b n : ℂ) * Complex.I * d i)) atTop (𝓝 1)) :
    Tendsto (fun q : ℕ × ℂ =>
      ∑' i, ‖Complex.exp (-(↑(b q.1) * Complex.I + q.2) * d i) - 1‖ * p i)
      (atTop ×ˢ 𝓝 0) (𝓝 0) := by
  let f := fun (q : ℕ × ℂ) (i : ι) =>
    ‖Complex.exp (-(↑(b q.1) * Complex.I + q.2) * d i) - 1‖ * p i
  have ht (i : ι) : Tendsto (fun q => f q i) (atTop ×ˢ 𝓝 0) (𝓝 0) := by
    have hh : Tendsto (fun q : ℕ × ℂ => Complex.exp (-q.2 * d i)) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun w : ℂ => Complex.exp (-w * d i)) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    have he := (((hb i).comp tendsto_fst).mul hh).sub_const 1
    have hn := he.norm.mul_const (p i)
    simp only [one_mul,sub_self,norm_zero,zero_mul] at hn
    refine hn.congr' (.of_forall fun q => ?_)
    simp only [f,Function.comp_apply]
    rw [show -(↑(b q.1) * Complex.I + q.2) * d i =
      -(b q.1 : ℂ) * Complex.I * d i + -q.2 * d i by ring, Complex.exp_add]

  have hm : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : ℂ),
      ∀ i, ‖f q i‖ ≤ 2 * (p i * Real.exp (a*d i)) := by
    filter_upwards [tendsto_snd.eventually (ball_mem_nhds (0 : ℂ) ha)] with q hq i
    rw [dist_zero_right] at hq
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f q i from mul_nonneg (norm_nonneg _) (hp i))]
    exact multiplier_bound (hd i) (hp i) _ hq.le
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun _ => (0 : ℝ)) (hs.mul_left 2) ht hm

end
end Flows.Framework.YoungStructure.Obstruction
