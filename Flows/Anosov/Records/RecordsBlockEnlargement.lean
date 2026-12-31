module

public import Flows.Anosov.Records.RecordsInitial

/-! # Uniform enlargement on partition intervals -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Visits Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {l η H b δ ρ k C : ℝ} {F : M → ℝ} {K : ℕ}

/-- Sublevel on an arc.
Restrict the improper integral to the labels. -/
def level (A : Flow M) (F : M → ℝ) (I : ArcCell) (γ : ℝ → M) (b : ℝ) :=
  I.labels ∩ {x | improper A F (γ x) ≤ ENNReal.ofReal b}

/-- Measurable sublevel.
Extend the arc measurably off the interval. -/
theorem measurable_level {I : ArcCell} {γ : ℝ → M} (hγ : ContinuousOn γ I.labels)
    (hf : Continuous F) : MeasurableSet (level A F I γ b) := by
  classical
  borelize M
  have hi : MeasurableSet I.labels := measurableSet_Ico
  have hg := hγ.measurable_piecewise (continuous_const (y := γ I.left)).continuousOn hi
  have hm := hi.inter (measurableSet_le ((improper_measurable A hf).comp hg)
    (measurable_const (a := ENNReal.ofReal b)))
  convert hm using 1
  ext x
  by_cases hx : x ∈ I.labels <;> simp [level,hx]

/-- Jacobian samples.
Write the signed sample in terms of the Jacobian. -/
theorem initial_sample (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (he : 0 < η) (hf : Framework.HolderControl (divergence v) η H) (δ : ℝ)
    (γ : ℝ → M) (x : ℝ) (i : ℕ) :
    ENNReal.ofReal (exp (logJac v γ i x - δ*i)) ≤
      ENNReal.ofReal (exp (H+|δ|)) * improper A (signed (divergence v) δ true) (γ x) := by
  have hu := signed_holder hf δ true
  have hi := improper_sample (A := A) (hu.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hu.bound x)) (γ x) i
  rw [Relative.jac_sample v hv (hf.continuous he)] at hi
  rw [logJac,sub_eq_neg_add,exp_add,exp_log (v.jac_pos _ _),← neg_mul]
  exact hi

variable [MeasurableSpace M] [BorelSpace M]

/-- Uniform enlargement.
Control the normalized mass and both endpoint inequalities on records. -/
theorem block_enlargement (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (he : 0 < η) (hf : Framework.HolderControl (divergence v) η H) (hl : 0 < l)
    (hb : 0 < b) (hd : 0 ≤ δ) (hK : 0 < K) (hr : 0 < ρ) (hk : 0 < k) (hC : 0 < C) :
    ∃ b₁ D : ℝ, b ≤ b₁ ∧ 0 < D ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ P : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l,
        let F := signed (divergence v) δ true
        let U := level A F I γ b₁
        MeasurableSet U ∧ level A F I γ b ⊆ U ∧
        ∀ n : ℕ, ∀ Q ∈ (P.atBlock n).cells,
          ((Q.labels ∩ level A F I γ b).Nonempty →
            ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν Q.labels ≠ 0 →
            ∀ (ξ : Measure M) [IsFiniteMeasure ξ],
              (∀ E, MeasurableSet E →
                k*(arcMeasure ν Q.labels γ).real (A.act (K*n:ℕ) ⁻¹' E) ≤ ξ.real E) →
              (∫⁻ p, (improper A F p)^ρ ∂ξ) ≤ ENNReal.ofReal C →
              1/2 ≤ ((ν Q.labels)⁻¹ • ν.restrict Q.labels).real U) ∧
          ((Q.labels ∩ U).Nonempty → Record (height K δ (logJac v γ)) n Q.labels →
            ∀ x ∈ Q.labels, ∀ i ≤ K*n, v.jac i (γ x) ≤ D*exp (2*δ*i) ∧
              v.jac i (γ x)/v.jac (K*n:ℕ) (γ x) ≤ D*exp (2*δ*((K*n:ℕ) - (i:ℝ)))) := by
  have hF := signed_holder hf δ true
  obtain ⟨L,hL,_,hu⟩ := through_cell A he hF hl hb
  obtain ⟨D,_,hg⟩ := distortion v hv he hf hl
  let b₁ := max b (L*(1+(2*(k⁻¹*C))^ρ⁻¹))
  have hb₁ : b ≤ b₁ := le_max_left _ _
  refine ⟨b₁,exp (max (D+log (exp (H+|δ|)*b₁)) ((H+δ)*K+2*D)),hb₁,exp_pos _,?_⟩
  intro I γ hγ P F U
  have h₀ : ContinuousOn γ I.labels := fun x hx =>
    (hγ.smooth x (Ico_subset_Icc_self hx)).continuousAt.continuousWithinAt
  refine ⟨measurable_level h₀ (hF.continuous he),
    fun x hx => ⟨hx.1,hx.2.trans (ENNReal.ofReal_le_ofReal hb₁)⟩,?_⟩
  intro n Q hq
  have hQ : MeasurableSet Q.labels := measurableSet_Ico
  have hs := (P.atBlock n).sub Q hq
  constructor
  · rintro ⟨x,hx,hx'⟩ ν _ hp ξ _ ht hi
    let μ := (ν Q.labels)⁻¹ • ν.restrict Q.labels
    have hμ : μ univ = 1 := by
      unfold μ
      rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
    have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
    have hμ' : μ.real univ = 1 := by simp [Measure.real,hμ]
    have hm : ∀ᵐ y ∂μ, y ∈ Q.labels := Measure.ae_smul_measure (ae_restrict_mem hQ) _
    obtain ⟨hfin,hg',hpow⟩ := terminal_power hp ((h₀.mono hs).aemeasurable hQ)
      hk hC.le hr ht (hF.continuous he) hi
    have hu' := hu I γ hγ K P n Q hq ⟨x,Ico_subset_Icc_self hx,hx'.2⟩
    have he' := enlarge (B := fun y => improper A F (γ y)) (b := b)
      (Z := level A F I γ b) (fun _ hy => hy.2) hμ' (mul_pos (inv_pos.mpr hk) hC)
      hr hL.le (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hg' hpow
      ((hm.and hfin).mono fun y hy => hu' y (Ico_subset_Icc_self hy.1) hy.2)
    refine he'.2.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
    filter_upwards [hm] with y hy hy'
    exact ⟨hs hy,hy'⟩
  rintro ⟨x,hx,hx'⟩ hr' y hy i hi
  have hz := initial_bound (f := logJac v γ) (K := K) (n := n) (Q := Q.labels)
    (exp_pos _) (hb.trans_le hb₁) (fun z _ j _ => initial_sample v hv he hf δ γ z j)
    ⟨x,hx,hx'.2⟩
  have hboth := both_ends hK hd hr' (D := D)
    (fun j hj z hz' w hw => (le_abs_self _).trans (hg I γ hγ K P n Q hq j hj
      z (Ico_subset_Icc_self hz') w (Ico_subset_Icc_self hw)))
    (fun z _ _ _ _ hj hj' => short_increment v hv he hf γ hd hj hj' z) hz y hy i hi
  simpa only [logJac,exp_log (v.jac_pos _ _)] using hboth

end Flows.Anosov.Records
