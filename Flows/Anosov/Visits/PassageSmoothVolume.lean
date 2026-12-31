module

public import Flows.Anosov.Visits.VisitsDivergenceHolder
public import Flows.Anosov.Orientation.OrientationSigns
public import Mathlib.Geometry.Manifold.BumpFunction

/-! # Construction of a smooth volume form -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff BigOperators
noncomputable section
namespace Flows.Anosov.Passage.SmoothVolume
open Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

open scoped Classical

/-- Ordered basis.
Fix a basis of the model space for determinants. -/
def e := Module.finBasisOfFinrankEq (R := ℝ) (M := Space)
    (show Module.finrank ℝ Space = 3 by simp [Space])

/-- Local volume form.
Pull the determinant back by the preferred chart. -/
def localForm (x : M) : Volume M :=
  fun p => e.det.compLinearMap (mfderiv I₃ I₃ (chartAt Space x) p).toLinearMap

/-- Local formula.
Read the oriented determinant in the preferred chart at the base point. -/
theorem local_eval [IsManifold I₃ 1 M] {x p : M}
    (hp : p ∈ (chartAt Space x).source) (v : Fin 3 → TangentSpace I₃ p) :
    localForm x p v = Orientation.jac p x p * e.det v := by
  change e.det ((mfderiv I₃ I₃ (chartAt Space x) p).toLinearMap ∘ v) = _
  rw [mfderiv_chartAt_eq_tangentCoordChange hp]
  exact e.det_comp (tangentCoordChange I₃ p x p).toLinearMap (show Fin 3 → Space from v)

/-- Nonzero determinant.
Evaluate on a linearly independent frame. -/
theorem frame_det {v : Fin 3 → Space} (h : LinearIndependent ℝ v) :
    e.det v ≠ 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank h
    (show Fintype.card (Fin 3) = Module.finrank ℝ Space by simp [Space])
  have he : (⇑b) = v := by simp [b]
  rw [← he]
  exact (e.isUnit_det b).ne_zero

/-- Finite covering by smooth weights.
Keep each weight supported inside its preferred domain. -/
theorem bumps [CompactSpace M] [IsManifold I₃ ∞ M] (U : M → Set M) (h : ∀ p, U p ∈ 𝓝 p) :
    ∃ (w : ∀ p : M, SmoothBumpFunction I₃ p) (F : Finset M),
      (∀ p, tsupport (w p) ⊆ U p) ∧ ∀ z : M, ∃ p ∈ F, 0 < w p z := by
  choose w _ hw using fun p => (SmoothBumpFunction.nhds_basis_tsupport (I := I₃) p).mem_iff.mp (h p)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun p => {z | 0 < w p z})
    (fun p => isOpen_lt continuous_const (w p).continuous)
    (fun z _ => mem_iUnion.mpr ⟨z,show 0 < w z z by rw [(w z).eq_one]; norm_num⟩)
  refine ⟨w,F,hw,?_⟩
  intro z
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  exact ⟨p,hp,hz⟩

/-- Weighted sum of forms.
Use the orientation signs to add the local forms. -/
def form (F : Finset M) (s : M → ℝ) (w : ∀ p : M, SmoothBumpFunction I₃ p) : Volume M :=
  fun z => ∑ p ∈ F, (w p z * s p) • localForm p z

/-- Evaluation of the sum.
Evaluate each summand on the same frame. -/
theorem form_eval (F : Finset M) (s : M → ℝ) (w : ∀ p : M, SmoothBumpFunction I₃ p)
    (z : M) (v : Fin 3 → TangentSpace I₃ z) :
    form F s w z v = ∑ p ∈ F, w p z * s p * localForm p z v := by
  simp [form]

/-- Nonvanishing of the form.
Use the consistent signs and one strictly positive weight. -/
theorem form_ne [IsManifold I₃ 1 M] {F : Finset M} {U : M → Set M} {s : M → ℝ}
    {w : ∀ p : M, SmoothBumpFunction I₃ p}
    (hs : ∀ p, U p ⊆ (chartAt Space p).source)
    (hj : ∀ p z, z ∈ U p → 0 < s z * s p * Orientation.jac z p z)
    (hw : ∀ p, tsupport (w p) ⊆ U p) (hc : ∀ z, ∃ p ∈ F, 0 < w p z)
    (z : M) (v : Fin 3 → TangentSpace I₃ z) (hv : LinearIndependent ℝ v) :
    form F s w z v ≠ 0 := by
  have hp {p : M} (h : w p z ≠ 0) : z ∈ U p :=
    hw p (subset_closure (show z ∈ Function.support (w p) from h))
  let f (p : M) := w p z * (s z * s p * Orientation.jac z p z)
  have hf : 0 < ∑ p ∈ F, f p := by
    apply Finset.sum_pos'
    · intro p _
      by_cases h : w p z = 0
      · simp [f,h]
      exact mul_nonneg (w p).nonneg (hj p z (hp h)).le
    obtain ⟨p,hp',h⟩ := hc z
    exact ⟨p,hp',mul_pos h (hj p z (hp h.ne'))⟩
  have he : s z * form F s w z v = (∑ p ∈ F, f p) * e.det v := by
    rw [form_eval,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : w p z = 0
    · simp [f,h]
    rw [local_eval (hs p (hp h))]
    unfold f
    ring
  intro h
  rw [h,mul_zero] at he
  exact mul_ne_zero hf.ne' (frame_det hv) he.symm

/-- Smooth determinant.
Use multilinearity on the model space. -/
theorem det_smooth : ContDiff ℝ ∞ (fun v : Fin 3 → Space => e.det v) := by
  simp only [Module.Basis.det_apply,Matrix.det_apply,Module.Basis.toMatrix_apply]
  have h (i j : Fin 3) : ContDiff ℝ ∞ (fun v : Fin 3 → Space => e.repr (v i) j) :=
    (e.coord j).toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => Space) i)
  fun_prop

/-- Twice differentiable determinant.
Restrict smoothness to order two. -/
theorem det_regular : ContDiff ℝ 2 (fun v : Fin 3 → Space => e.det v) :=
  det_smooth.of_le (by simp)

/-- Continuity on moving frames.
Evaluate the local weighted form on continuous tangent vectors. -/
theorem summand_continuous [IsManifold I₃ ∞ M] (p : M) (s : ℝ) (w : SmoothBumpFunction I₃ p)
    (g : Coordinates → M) (v : Fin 3 → ∀ x, TangentSpace I₃ (g x))
    (x : Coordinates) (hg : ContinuousAt g x)
    (hv : ∀ i, ContinuousAt (fun z => (⟨g z,v i z⟩ : TangentBundle I₃ M)) x) :
    ContinuousAt (fun z => w (g z) * s * localForm p (g z) (fun i => v i z)) x := by
  by_cases h : g x ∈ tsupport w
  · have hp := w.tsupport_subset_chartAt_source h
    have hc : ContMDiffOn I₃ I₃ 3 (chartAt Space p) (chartAt Space p).source := contMDiffOn_chart
    have hh := hc.contMDiffAt ((chartAt Space p).open_source.mem_nhds hp)
    have ht : ContinuousAt (fun z => fun i => (show Space from
        mfderiv I₃ I₃ (chartAt Space p) (g z) (v i z))) x := by
      refine continuousAt_pi.mpr fun i => ?_
      have ht' := hh.continuousAt_tangentMap (by decide)
        (x₀ := (⟨g x,v i x⟩ : TangentBundle I₃ M))
      exact ((tangentBundleModelSpaceHomeomorph I₃).continuous.continuousAt.comp
        (ht'.comp (f := fun z => (⟨g z,v i z⟩ : TangentBundle I₃ M)) (hv i))).snd
    exact ((w.continuous.continuousAt.comp hg).mul continuousAt_const).mul
      (det_regular.continuous.continuousAt.comp ht)
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [hg (isClosed_tsupport w |>.isOpen_compl |>.mem_nhds h)] with z hz
  have h₀ : w (g z) = 0 := by
    by_contra h'
    exact hz (subset_closure (show g z ∈ Function.support w from h'))
  simp [h₀]

/-- Local density.
Differentiate the change of coordinates inside the preferred chart. -/
theorem local_density [IsManifold I₃ ∞ M] (p : M) {b : Chart M}
    (hb : Normal.Smooth b) {x : Coordinates} (hx : x ∈ b.target)
    (hp : b.symm x ∈ (chartAt Space p).source) :
    ContDiffAt ℝ 2 (fun z => localForm p (b.symm z) (frame b z)) x := by
  let c := chartAt Space p
  let F := c ∘ b.symm
  let v : Fin 3 → Coordinates := ![(0,1),((1,0),0),((0,1),0)]
  have h₁ := hb.2.contMDiffAt (b.open_target.mem_nhds hx)
  have hc : ContMDiffOn I₃ I₃ 3 c c.source := contMDiffOn_chart
  have h₂ := hc.contMDiffAt (c.open_source.mem_nhds hp)
  have hF : ContDiffAt ℝ 3 F x := contMDiffAt_iff_contDiffAt.mp (h₂.comp x h₁)
  have hd : ContDiffAt ℝ 2 (fun z => fderiv ℝ F z) x := hF.fderiv_right (by decide)
  have hv : ContDiffAt ℝ 2 (fun z i => fderiv ℝ F z (v i)) x :=
    contDiffAt_pi.mpr fun _ => hd.clm_apply contDiffAt_const
  apply (det_regular.contDiffAt.comp x hv).congr_of_eventuallyEq
  filter_upwards [b.open_target.mem_nhds hx,
    h₁.continuousAt (c.open_source.mem_nhds hp)] with z hz hz'
  change e.det ((mfderiv I₃ I₃ c (b.symm z)).toLinearMap ∘ frame b z) =
    e.det (fun i => fderiv ℝ F z (v i))
  congr 1
  funext i
  have hg := (hc.contMDiffAt (c.open_source.mem_nhds hz')).mdifferentiableAt (by decide)
  have hf := (hb.2.contMDiffAt (b.open_target.mem_nhds hz)).mdifferentiableAt (by decide)
  have he := mfderiv_comp_apply z hg hf (v i)
  rw [mfderiv_eq_fderiv] at he
  exact he.symm

/-- Weighted density.
Use the support condition at chart boundaries. -/
theorem weighted_density [IsManifold I₃ ∞ M] (p : M) (s : ℝ) (w : SmoothBumpFunction I₃ p)
    {b : Chart M} (hb : Normal.Smooth b) {x : Coordinates} (hx : x ∈ b.target) :
    ContDiffAt ℝ 2 (fun z => w (b.symm z) * s * localForm p (b.symm z) (frame b z)) x := by
  have h := hb.2.contMDiffAt (b.open_target.mem_nhds hx)
  by_cases hp : b.symm x ∈ tsupport w
  · have hw : ContMDiffAt I₃ 𝓘(ℝ, ℝ) 3 w (b.symm x) := w.contMDiffAt.of_le (by decide)
    have h' := contMDiffAt_iff_contDiffAt.mp (hw.comp x h)
    exact (((h'.of_le (by decide : (2:ℕ∞ω) ≤ 3)).mul contDiffAt_const)).mul
      (local_density p hb hx (w.tsupport_subset_chartAt_source hp))
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [h.continuousAt (isClosed_tsupport w |>.isOpen_compl |>.mem_nhds hp)] with z hz
  have h₀ : w (b.symm z) = 0 := by
    by_contra h'
    exact hz (subset_closure (show b.symm z ∈ Function.support w from h'))
  simp [h₀]

/-- Regularity of the density.
Use nonvanishing to pass to the absolute density. -/
theorem density_regular {F : Finset M} {s : M → ℝ} {w : ∀ p : M, SmoothBumpFunction I₃ p}
    (h : Reference A (form F s w)) {b : Chart M} (hb : Normal.Smooth b) :
    ContDiffOn ℝ 2 (chartDensity (form F s w) b) b.target := by
  let := A.smooth
  intro x hx
  let f := fun z => form F s w (b.symm z) (frame b z)
  have hf : ContDiffAt ℝ 2 f x := by
    simp only [f,form_eval]
    exact ContDiffAt.sum (fun p _ => weighted_density p (s p) (w p) hb hx)
  have hn : f x ≠ 0 := abs_pos.mp (Visits.smooth_density_pos h hb hx)
  change ContDiffWithinAt ℝ 2 (fun z => |f z|) b.target x
  apply ContDiffAt.contDiffWithinAt
  rcases hn.lt_or_gt with hl|hl
  · apply hf.neg.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    exact abs_of_neg hz
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hl)] with z hz
  exact abs_of_pos hz

/-- Smooth volume form.
Require smooth coefficients in the preferred charts. -/
def Smooth (V : Volume M) : Prop :=
  ∀ p : M,
    let c := chartAt Space p
    ContDiffOn ℝ ∞ (fun z : Space => V (c.symm z)
      (fun i => mfderiv I₃ I₃ c.symm z (e i))) c.target

/-- Smooth weighted form.
Use smooth transitions in the preferred atlas. -/
theorem weighted_smooth [IsManifold I₃ ∞ M] (p q : M) (s : ℝ) (w : SmoothBumpFunction I₃ p)
    {x : Space} (hx : x ∈ (chartAt Space q).target) :
    let c := chartAt Space q
    ContDiffAt ℝ ∞ (fun z => w (c.symm z) * s *
      localForm p (c.symm z) (fun i => mfderiv I₃ I₃ c.symm z (e i))) x := by
  let c := chartAt Space q
  let d := chartAt Space p
  have hc : ContMDiffOn I₃ I₃ ∞ c.symm c.target := contMDiffOn_chart_symm
  have h₁ := hc.contMDiffAt (c.open_target.mem_nhds hx)
  by_cases h : c.symm x ∈ tsupport w
  · have hp := w.tsupport_subset_chartAt_source h
    have hd : ContMDiffOn I₃ I₃ ∞ d d.source := contMDiffOn_chart
    have h₂ := hd.contMDiffAt (d.open_source.mem_nhds hp)
    have hw := contMDiffAt_iff_contDiffAt.mp (w.contMDiffAt.comp x h₁)
    have hF : ContDiffAt ℝ ∞ (d ∘ c.symm) x := contMDiffAt_iff_contDiffAt.mp (h₂.comp x h₁)
    have hh : ContDiffAt ℝ ∞ (fderiv ℝ (d ∘ c.symm)) x := hF.fderiv_right (by simp)
    have hv : ContDiffAt ℝ ∞ (fun z i => fderiv ℝ (d ∘ c.symm) z (e i)) x :=
      contDiffAt_pi.mpr fun _ => hh.clm_apply contDiffAt_const
    apply (hw.mul contDiffAt_const).mul
    apply (det_smooth.contDiffAt.comp x hv).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hx,
      h₁.continuousAt (d.open_source.mem_nhds hp)] with z hz hz'
    change e.det ((mfderiv I₃ I₃ d (c.symm z)).toLinearMap ∘
      (fun i => mfderiv I₃ I₃ c.symm z (e i))) = e.det (fun i => fderiv ℝ (d ∘ c.symm) z (e i))
    congr 1
    funext i
    have hg := (hd.contMDiffAt (d.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
    have hf := (hc.contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he := mfderiv_comp_apply z hg hf (e i)
    rw [mfderiv_eq_fderiv] at he
    exact he.symm
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [h₁.continuousAt (isClosed_tsupport w |>.isOpen_compl |>.mem_nhds h)] with z hz
  have h₀ : w (c.symm z) = 0 := by
    by_contra h'
    exact hz (subset_closure (show c.symm z ∈ Function.support w from h'))
  simp [c] at h₀
  simp [h₀]

/-- Smoothness of the sum.
Combine the finitely many weighted coefficients. -/
theorem form_smooth [IsManifold I₃ ∞ M] (F : Finset M) (s : M → ℝ)
    (w : ∀ p : M, SmoothBumpFunction I₃ p) :
    Smooth (form F s w) := by
  intro q
  dsimp only
  intro z hz
  simp only [form_eval]
  exact (ContDiffAt.sum (fun p _ => weighted_smooth p q (s p) (w p) hz)).contDiffWithinAt

end Flows.Anosov.Passage.SmoothVolume
