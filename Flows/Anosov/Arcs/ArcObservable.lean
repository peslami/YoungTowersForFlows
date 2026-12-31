module

public import Flows.Anosov.Arcs.ArcExtend
public import Flows.Anosov.Arcs.ArcWeight

/-! # The thickened observable and projection to the reference arc -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}

variable {γ v δ C E : ℝ} {w k : ℝ → ℝ}

/-- Normalized transverse and height factors. -/
structure Cutoffs (b : Box P) (v δ : ℝ) (w k : ℝ → ℝ) (C E : ℝ) : Prop where
  vertical : Factor b.σ w C
  margin : ∀ x : ℝ, ∀ y ∈ Function.support w, |b.D (x,y) - b.D (x,v)| < b.h/4
  height : Factor volume k E
  support : Function.support k ⊆ ball 0 δ
  small : δ ≤ b.h/4

theorem Cutoffs.inside {b : Box P} (h : Cutoffs b v δ w k C E) (z : Coordinates)
    (hw : w z.1.2 ≠ 0) (hk : k (shifted b v z) ≠ 0) : |z.2| < b.h/2 := by
  have he := mem_ball.mp (h.support hk)
  rw [Real.dist_eq,sub_zero,shifted] at he
  have hd := h.margin z.1.1 z.1.2 hw
  have hu : |z.2| - |b.D z.1 - b.D (z.1.1,v)| ≤
      |z.2 - (b.D z.1 - b.D (z.1.1,v))| := abs_sub_abs_le_abs_sub _ _
  change |b.D z.1 - b.D (z.1.1,v)| < b.h/4 at hd
  linarith only [he,hu,h.small,hd]


/-- Uniform Hölder cost of the thickened test.
The exponent and constant precede both the stable label and the height radius. -/
theorem observable (b : Box P) (hp : ContinuousOn (place b) (parameters b)) (ho : OpenBox b) (hγ : γ ∈ Ioc (0 : ℝ) 1) :
    ∃ α D C : ℝ, α ∈ Ioc (0 : ℝ) 1 ∧ 0 < D ∧ 0 < C ∧
      ∀ v ∈ b.J, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ b.h/4 →
      ∃ w k, Cutoffs b v δ w k C (2/δ^2) ∧
      ∀ f : ℝ → ℝ, Function.support f ⊆ b.inner → ∀ F,
      HolderControl (fun x : b.I => f x) γ F →
      HolderControl (spread b (weight b v f w k)) α (D/δ^2*F) := by
  obtain ⟨S,C,hs,hi,hc,h⟩ := stable_cutoffs b
  obtain ⟨β,L,hβ,hl,hl'⟩ := weight_bound b hγ hc
  obtain ⟨α,K,hα,hk,hk'⟩ := extend_bound b hp ho hs hi hβ
  refine ⟨α,2*K*L,C,hα,by positivity,hc,?_⟩
  intro v hv δ hd h₁ h₂
  obtain ⟨w,hw,hw',hm⟩ := h v hv
  obtain ⟨k,hκ,hu⟩ := height_factor hd h₁
  have hh : Cutoffs b v δ w k C (2/δ^2) := ⟨hw,hm,hκ,hu,h₂⟩
  refine ⟨w,k,hh,?_⟩
  intro f hs' F hf
  rw [show 2*K*L/δ^2*F = K*(L*(2/δ^2)*F) by ring]
  apply hk' _ _ (hl' v _ _ _ F _ hf hw hκ)
  intro z _ hz
  have hf' : f z.1.1 ≠ 0 := fun hv' => hz (by simp [weight,hv'])
  have hW : w z.1.2 ≠ 0 := fun hv' => hz (by simp [weight,hv'])
  have hS : k (shifted b v z) ≠ 0 := fun hv' => hz (by simp [weight,hv'])
  exact ⟨⟨hs' hf',hw' hW⟩,abs_le.mp (hh.inside z hW hS).le⟩

variable [BorelSpace M]

/-- Reading the point of the reference arc.
The extension away from the image may take arbitrary values. -/
theorem projection (b : Box P) (hp : ContinuousOn (place b) (parameters b)) (hv : v ∈ b.J) :
    ∃ R : M → M, Measurable R ∧ ∀ z ∈ parameters b, R (place b z) = b.arc z.1.1 v := by
  have hm : MeasurableSet (parameters b) :=
    (b.compact.measurableSet.prod b.stableCompact.measurableSet).prod measurableSet_Ioo
  have hi : InjOn (place b) (parameters b) := b.inj
  have he := hp.measurableEmbedding hm hi
  have hc : Continuous (fun z : parameters b => b.arc z.val.1.1 v) :=
    b.joint.comp_continuous (continuous_subtype_val.fst.fst.prodMk continuous_const)
      (fun z => ⟨z.property.1.1,hv⟩)
  obtain ⟨R,hR,hr⟩ := he.exists_measurable_extend hc.measurable (fun x => ⟨x⟩)
  exact ⟨R,hR,fun z hz => congrFun hr ⟨z,hz⟩⟩

end Flows.Anosov.Arcs
