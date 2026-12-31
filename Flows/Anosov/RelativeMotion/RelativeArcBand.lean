module

public import Flows.Anosov.RelativeMotion.RelativeInnerStop
public import Flows.Anosov.Scales.ScalesBand

/-! # Trimming a tracked band -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Relative
open Passage Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {n : ℕ} {l r a b x : ℝ}

/-- Prescribed width.
Interpolate both endpoints toward the fixed label. -/
theorem trim_width {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) (hr : 0 < r) (hw : r ≤ |f b - f a|) :
    ∃ c d, c < d ∧ x ∈ Icc c d ∧ Icc c d ⊆ Icc a b ∧ |f d - f c| = r := by
  let g := fun u t : ℝ => x+t*(u-x)
  have hc (u) : Continuous (g u) := by unfold g; fun_prop
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g a t ∈ Icc a x := by
    unfold g
    constructor <;> nlinarith [ht.1,ht.2,hx.1]
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g b t ∈ Icc x b := by
    unfold g
    constructor <;> nlinarith [ht.1,ht.2,hx.2]
  have hh : ContinuousOn (fun t => |f (g b t) - f (g a t)|) (Icc (0:ℝ) 1) :=
    ((hf.comp (hc b).continuousOn fun t ht => Icc_subset_Icc_left hx.1 (h₂ t ht)).sub
      (hf.comp (hc a).continuousOn fun t ht => Icc_subset_Icc_right hx.2 (h₁ t ht))).abs
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hh
    (show r ∈ Icc _ _ from ⟨by simpa [g] using hr.le,by simpa [g] using hw⟩)
  have ha := h₁ t ht
  have hb := h₂ t ht
  refine ⟨g a t,g b t,?_,⟨ha.2,hb.1⟩,Icc_subset_Icc ha.1 hb.2,he⟩
  refine lt_of_le_of_ne (ha.2.trans hb.1) ?_
  intro heq
  dsimp only at he
  rw [heq,sub_self,abs_zero] at he
  exact hr.ne he

/-- Restriction of a slice.
Preserve tracking under restriction around the fixed label. -/
theorem sub_slice {R : Slice U n P.r} {S : Itinerary A n}
    (ht : R.Tracks P.s S) {I : Set ℝ} (hx : R.x₀ ∈ I) (hi : I ⊆ R.I) :
    ∃ F : Slice U n P.r, F.Tracks P.s S ∧ F.I = I ∧ F.J = R.J := by
  let F : Slice U n P.r :=
    ⟨I,R.J,R.point,R.x₀,R.y₀,hx,R.hy,R.reference,
      fun u hu => R.labels u (hi hu),
      fun u hu v hv => R.unstable u (hi hu) v (hi hv),
      fun u hu => R.stable u (hi hu)⟩
  obtain ⟨hW,hw,t,hh,hf⟩ := ht
  exact ⟨F,⟨hW,hw,t,hh,fun u hu => hf u (hi hu)⟩,rfl,rfl⟩

/-- Terminal width equality.
Trim the band with the stable interval unchanged. -/
theorem trim_band (Q : Band P n l) (hr : 0 < r) (hl : r ≤ l) :
    ∃ D : Band P n r, D.U = Q.U ∧ D.S = Q.S ∧ D.R.J = Q.R.J ∧
      Icc D.a D.b ⊆ Icc Q.a Q.b ∧ D.c = Q.c ∧ D.d = Q.d ∧
      |coord D.S.f n D.b - coord D.S.f n D.a| = r := by
  have hc : ContinuousOn (coord Q.S.f n) (Icc Q.a Q.b) := by
    intro x hx
    exact ((P.regular Q.track).1.derivative le_rfl
      (Q.first.ge hx)).1.continuousAt.continuousWithinAt
  obtain ⟨a,b,hab,hx,hi,he⟩ :=
    trim_width hc (Q.first.le Q.R.hx) hr (hl.trans Q.reached)
  obtain ⟨F,ht,hI,hJ⟩ := sub_slice Q.track hx (hi.trans Q.first.ge)
  let D : Band P n r :=
    ⟨Q.U,F,Q.S,ht,a,b,Q.c,Q.d,hab,Q.ver,hI,Q.second.trans hJ.ge,hi.trans Q.inner,Q.stable,he.ge⟩
  exact ⟨D,rfl,rfl,hJ,hi,rfl,rfl,he⟩

end Flows.Anosov.Relative
