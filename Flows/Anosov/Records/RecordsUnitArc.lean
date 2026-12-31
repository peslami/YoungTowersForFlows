module

public import Flows.Anosov.Records.RecordsTravelled
public import Flows.Anosov.Sections.SectionArcDistance
public import Flows.Anosov.Passages.PassageLength

/-! # Lengths on transported cells -/

@[expose] public section
open Set Real Manifold MeasureTheory Bundle
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
  {I Q : ArcCell} {γ : ℝ → M} {l x y a b : ℝ}

/-- Length between labels.
Subtract the arc coordinates at the two endpoints. -/
theorem length_between (h : A.UnstableSegment γ a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    let := A.metric
    pathELength I₃ γ x y = ENNReal.ofReal (A.arcCoord γ a y - A.arcCoord γ a x) := by
  let := A.metric
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hi := ((h.speed_continuous.mono hs).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self
  change pathELength I₃ γ x y = _
  rw [pathELength_eq_lintegral_mfderiv_Ioo,h.difference hx hy,arcCoord,
    intervalIntegral.integral_of_le hxy,integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => A.len_nonneg _ _)]
  exact lintegral_congr (fun _ => (ofReal_norm _).symm)

/-- Unit interval parametrization.
Allow either orientation of the segment. -/
theorem unit_arc (h : A.UnstableSegment γ a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ σ, Tangent A.unstable σ ∧ σ 0 = γ x ∧ σ 1 = γ y ∧
      length A σ = ENNReal.ofReal |A.arcCoord γ a y - A.arcCoord γ a x| := by
  let := A.metric
  let f : ℝ → ℝ := fun t => (y-x)*t+x
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hd := hf.differentiable one_ne_zero
  have h₀ : f 0 = x := by simp [f]
  have h₁ : f 1 = y := by simp [f]
  have hm : MapsTo f (Icc 0 1) (Icc a b) := by
    intro t ht
    rw [show f t = (1-t) • x + t • y by simp only [f,smul_eq_mul]; ring]
    exact convex_Icc _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc a b) :=
    fun z hz => (h.smooth z hz).contMDiffWithinAt
  refine ⟨γ ∘ f,⟨hg.comp hf.contMDiff.contMDiffOn hm,?_⟩,
    congrArg γ h₀,congrArg γ h₁,?_⟩
  · intro t ht
    have hz := hm (Ioo_subset_Icc_self ht)
    have hg' := (h.smooth _ hz).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp_apply t hg' (hf.contMDiff.mdifferentiable one_ne_zero t)]
    have h' (v : ℝ) : mfderiv I₁ I₃ γ (f t) v ∈ A.unstable (γ (f t)) := by
      have hv := (A.unstable _).smul_mem v (h.tangent _ hz)
      rw [← map_smul] at hv
      have hv' : v • (1 : TangentSpace I₁ (f t)) = v := mul_one v
      rwa [hv'] at hv
    exact h' _
  unfold length
  rcases le_total x y with hxy|hyx
  · have hf' : MonotoneOn f (Icc 0 1) :=
      fun _ _ _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)) _
    have hh := (hg.mono (Icc_subset_Icc hx.1 hy.2)).mdifferentiableOn one_ne_zero
    rw [pathELength_comp_of_monotoneOn zero_le_one hf' hd.differentiableOn
      (by rw [h₀,h₁]; exact hh),h₀,h₁,length_between h hx hy hxy,
      abs_of_nonneg (sub_nonneg.mpr (h.coord_strict.monotoneOn hx hy hxy))]
  have hf' : AntitoneOn f (Icc 0 1) :=
    fun _ _ _ _ h => add_le_add_left (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr hyx)) _
  have hh := (hg.mono (Icc_subset_Icc hy.1 hx.2)).mdifferentiableOn one_ne_zero
  rw [pathELength_comp_of_antitoneOn zero_le_one hf' hd.differentiableOn
    (by rw [h₀,h₁]; exact hh),h₀,h₁,length_between h hy hx hyx,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h.coord_strict.monotoneOn hy hx hyx))]

/-- Arc inside a cell.
Apply the upper width bound after transport. -/
theorem cell_arc (h : A.UnstableSegment γ I.left I.right)
    {K n : ℕ} (P : ArcPartitions I (fun i => travelled A γ I.left (K*i)) l)
    (hq : Q ∈ (P.atBlock n).cells) (hx : x ∈ Q.closed) (hy : y ∈ Q.closed) :
    ∃ σ, Tangent A.unstable σ ∧ σ 0 = A.act (K*n:ℕ) (γ x) ∧
      σ 1 = A.act (K*n:ℕ) (γ y) ∧ length A σ ≤ ENNReal.ofReal (2*l) := by
  have hs := ArcCell.closed_subset ((P.atBlock n).sub _ hq)
  have ht := h.transport (↑(K*n:ℕ))
  obtain ⟨σ,hσ,h₀,h₁,he⟩ := unit_arc ht (hs hx) (hs hy)
  refine ⟨σ,hσ,h₀,h₁,he.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  have hm (z) (hz : z ∈ Q.closed) :
      travelled A γ I.left (K*n) Q.left ≤ travelled A γ I.left (K*n) z ∧
      travelled A γ I.left (K*n) z ≤ travelled A γ I.left (K*n) Q.right :=
    ⟨ht.coord_strict.monotoneOn (hs (left_mem_Icc.mpr Q.lt.le)) (hs hz) hz.1,
      ht.coord_strict.monotoneOn (hs hz) (hs (right_mem_Icc.mpr Q.lt.le)) hz.2⟩
  refine le_trans ?_ (P.sized n _ hq).2
  change |travelled A γ I.left (K*n) y - travelled A γ I.left (K*n) x| ≤
    travelled A γ I.left (K*n) Q.right - travelled A γ I.left (K*n) Q.left
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hm y hy).2 (hm x hx).1,
    sub_le_sub (hm x hx).2 (hm y hy).1⟩

end Flows.Anosov.Records
