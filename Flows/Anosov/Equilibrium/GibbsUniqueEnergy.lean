module

public import Flows.Anosov.Equilibrium.GibbsUniqueTest

/-! # Entropy and strict loss of energy for a competing measure -/

@[expose] public section
open Set Metric Filter Real MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ ν : Measure M} {ε : ℝ}
variable [ChartedSpace Space M] {A : Flow M} {n : ℕ} {q b : Partition M} {r : ℝ}
variable {φ F : M → ℝ} {P α β K B ρ c C : ℝ}

omit [BorelSpace M] in
/-- Entropy upper bound.
The additive constant is allowed to depend on the arbitrary partition. -/
theorem entropy_upper {H : ℝ}
    (h : ∀ q : Partition M, ∃ D : ℝ, ∀ n : ℕ, 0 < n →
      A.refinedEntropy ν q n ≤ n*H+D) :
    A.entropy ν ≤ (H : EReal) := by
  apply iSup_le
  intro q
  obtain ⟨D,hd⟩ := h q
  have ht := (tendsto_const_div_atTop_nhds_zero_nat D).const_add H
  rw [add_zero] at ht
  apply ge_of_tendsto (EReal.tendsto_coe.mpr ht)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine le_trans (iInf_le (fun n : ℕ => ((A.refinedEntropy ν q (n+1) / ((n:ℝ)+1) : ℝ) : EReal)) m)
    (EReal.coe_le_coe ?_)
  have hh := hd _ hn
  rw [Nat.cast_succ] at hh ⊢
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm H]
  exact hh

/-- Integral with a perturbation.
Compute the two spatial integrals using invariance of the competitor
at every real time. -/
theorem Invariant.perturbed (hn : A.Invariant ν)
    (hφ : HolderControl φ α K) (ha : 0 < α) (hf : HolderControl F β B) (hb : 0 < β)
    (P ρ ε D : ℝ) {n : ℕ} (hn' : 0 < n) :
    let Z := fun x => A.logCost φ P n x + ρ * Visits.total A F n x - n*ε + D
    Integrable Z ν ∧ (∫ x, Z x ∂ν) =
      n * ((∫ x, φ x ∂ν) - P + ρ * (∫ x, F x ∂ν) - ε) + D := by
  let _ := A.compact
  let _ : IsFiniteMeasure ν := ⟨hn.1.trans_lt ENNReal.one_lt_top⟩
  intro Z
  have hi : Integrable (A.logCost φ P n) ν :=
    ((Visits.total_continuous A (hφ.continuous ha) n).sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (Visits.total A F n) ν :=
    (Visits.total_continuous A (hf.continuous hb) n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu := hn.logCost_integral hf hb 0 (show 0 < (n:ℝ) by positivity)
  simp only [logCost,mul_zero,sub_zero] at hu
  have ht := hi.add (hj.const_mul ρ)
  have hv : Integrable (fun x => A.logCost φ P n x + ρ * Visits.total A F n x - n*ε) ν :=
    ht.sub (integrable_const _)
  refine ⟨hv.add (integrable_const _),?_⟩
  unfold Z
  rw [integral_add hv (integrable_const _),integral_sub
      (show Integrable (fun x => A.logCost φ P n x + ρ * Visits.total A F n x) ν from ht)
        (integrable_const _),integral_add hi (hj.const_mul ρ),integral_const_mul,
      hn.logCost_integral hφ ha _ (by positivity),hu,integral_const,integral_const]
  simp only [smul_eq_mul,measureReal_def,hn.1,ENNReal.toReal_one]
  ring

/-- Energy comparison with arbitrary error.
The exponential bound may have zero rate. Each of the two errors
in the partition estimate is bounded by the prescribed tolerance. -/
theorem LowerGibbs.energy_bound [IsFiniteMeasure μ] (h : A.LowerGibbs μ φ P)
    (hφ : HolderControl φ α K) (ha : 0 < α) (hf : HolderControl F β B) (hb : 0 < β)
    (hρ : 0 < ρ) (hC : 0 < C) (he : 0 < ε)
    (hexp : ∀ t : ℝ, 0 ≤ t → (∫ x, exp (ρ * Visits.total A F t x) ∂μ) ≤ C * exp (-c*t))
    (hn : A.Invariant ν) (hm : 0 ≤ ∫ x, F x ∂ν) :
    A.energy φ ν ≤ ((P-c+2*ε : ℝ) : EReal) := by
  let _ := A.compact
  let _ : IsFiniteMeasure ν := ⟨hn.1.trans_lt ENNReal.one_lt_top⟩
  let s := P-c+2*ε-(∫ x, φ x ∂ν)
  suffices hh : A.entropy ν ≤ (s : EReal) by
    refine le_trans (add_le_add_left hh ((∫ x, φ x ∂ν : ℝ) : EReal)) ?_
    rw [← EReal.coe_add,show s + (∫ x, φ x ∂ν) = P-c+2*ε from sub_add_cancel _ _]
  apply entropy_upper
  intro q
  obtain ⟨b,r,hr,hcost,hs⟩ := q.auxiliary hn.1 he
  obtain ⟨d,hd,hg⟩ := h.perturb (hf.continuous hb) ρ he
  let u := min (r/2) d
  obtain ⟨D,hD⟩ := hg u ⟨lt_min (half_pos hr) hd,min_le_right _ _⟩
  have hs' : ∀ x y, b.code x = b.code y → dist x y < 2*u → q.code x = q.code y :=
    fun x y hx hh => hs x y hx (by linarith only [hh,show u ≤ r/2 from min_le_left _ _])
  refine ⟨log C-D,?_⟩
  intro n hpos
  obtain ⟨hi,hi'⟩ := hn.perturbed hφ ha hf hb P ρ ε D hpos
  have hw : Integrable (fun x => exp (ρ * Visits.total A F n x)) μ :=
    (continuous_exp.comp ((Visits.total_continuous A (hf.continuous hb) n).const_mul ρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu := hexp n (by positivity)
  rw [← exp_log hC,← exp_add] at hu
  have hh := orbit_entropy hn.1 hs' hi hw (fun _ => (exp_pos _).le) hu (hD n hpos)
  rw [hi'] at hh
  unfold s
  linarith only [hh,hn.word_cost hcost n hpos,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (mul_nonneg hρ.le hm)]

/-- Strict energy gap.
If the reference measure gives an exponentially decreasing integral
for the perturbation, every invariant measure with nonnegative
perturbation integral has energy strictly below the given pressure. -/
theorem LowerGibbs.energy_gap [IsFiniteMeasure μ] (h : A.LowerGibbs μ φ P)
    (hφ : HolderControl φ α K) (ha : 0 < α) (hf : HolderControl F β B) (hb : 0 < β)
    (hρ : 0 < ρ) (hC : 0 < C) (hc : 0 < c)
    (hexp : ∀ t : ℝ, 0 ≤ t → (∫ x, exp (ρ * Visits.total A F t x) ∂μ) ≤ C * exp (-c*t))
    (hn : A.Invariant ν) (hm : 0 ≤ ∫ x, F x ∂ν) :
    A.energy φ ν ≤ ((P-c/2 : ℝ) : EReal) := by
  have h' := h.energy_bound hφ ha hf hb hρ hC (show 0 < c/4 by positivity) hexp hn hm
  rwa [show P-c+2*(c/4) = P-c/2 by ring] at h'

/-- Pressure bound from lower mass.
Take the zero perturbation and let the entropy error decrease to zero.
The competitor may be any invariant measure of mass one. -/
theorem LowerGibbs.pressure_le (h : A.LowerGibbs μ φ P) (hm : A.Invariant μ)
    (hφ : HolderControl φ α K) (ha : 0 < α) :
    A.pressure φ ≤ (P : EReal) := by
  let _ : IsFiniteMeasure μ := ⟨hm.1.trans_lt ENNReal.one_lt_top⟩
  have hf : HolderControl (fun _ : M => (0:ℝ)) 1 0 :=
    ⟨le_rfl,by simp,by simp⟩
  have he : ∀ t : ℝ, 0 ≤ t →
      (∫ x, exp (1 * Visits.total A (fun _ => 0) t x) ∂μ) ≤ 1 * exp (-0*t) := by
    intro t _
    simp [Visits.total,measureReal_def,hm.1]
  refine iSup₂_le fun ν hn => ?_
  have ht : Tendsto (fun x : ℝ => P-0+2*x) (𝓝[>] 0) (𝓝 P) := by
    have hc : Continuous (fun x : ℝ => P-0+2*x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto (EReal.tendsto_coe.mpr ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h.energy_bound hφ ha hf one_pos one_pos one_pos hε he hn (by simp)

end Flows.Anosov.Flow
