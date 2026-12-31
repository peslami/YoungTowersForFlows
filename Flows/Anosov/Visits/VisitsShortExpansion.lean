module

public import Flows.Anosov.Visits.VisitsStoppedWidth

/-! # Measured expansion of short unstable intervals -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {δ : ℝ}

/-- Expansion of each short interval.
Allow either endpoint to be omitted from the assigned labels. -/
theorem short_expansion (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ s, MeasurePreserving (A.act s) μ μ) (hδ : 0 < δ) :
    ∃ ε l k r : ℝ, 0 < ε ∧ 0 < l ∧ 0 < k ∧ 0 < r ∧
    ∀ U, ∀ hU : U ∈ P.s, ∀ x y b : ℝ, ∀ hxb : x < b, b-x < ε →
      ∀ hi : Icc x b ⊆ ball (0:ℝ) U.r, ∀ hy : y ∈ ball (0:ℝ) U.r,
      ∀ D : Set ℝ, Ioo x b ⊆ D → D ⊆ Icc x b → MeasurableSet D →
      let hx := hi (left_mem_Icc.mpr hxb.le)
      let R := disk_origin U (inner_labels U hx) (inner_labels U hy)
      (B U hU).ν D ≠ 0 ∧ Expands A (AtlasFamily B δ l) k r (B U hU).ν
        (fun u => R.oU u y) D := by
  obtain ⟨k,hk,hk'⟩ := atlas_ratio B
  obtain ⟨C,hC,hT⟩ := terminal_diameter P
  let r := δ/2/C
  have hr : 0 < r := by unfold r; positivity
  have hrd : C*r < δ := ((le_div_iff₀' hC).mp le_rfl).trans_lt (half_lt_self hδ)
  obtain ⟨ε,l,hε,hl,h⟩ := stopped_width P hr
  refine ⟨ε,l,k,r,hε,hl,hk,hr,?_⟩
  intro U hU x y b hxb he hi hy D h₀ h₁ hm hx R
  obtain ⟨n,T,S,c,hT',hI,hJ,hc,hj,hB,hL,hγ,hτ⟩ := h U hU x y b hxb he hi hy
  let Q : Band P n l := ⟨U,T,S,hT',x,b,y,c,hxb,hc,hI,hJ.ge,hi,hj,hL.final⟩
  have hx' := left_mem_Icc.mpr hxb.le
  have hy' := left_mem_Icc.mpr hc.le
  have hγ' : TerminalArc A (fun u => Q.R.point u y) (Icc Q.a Q.b) n r := by
    change TerminalArc A (fun u => T.point u y) (Icc x b) n r
    simpa only [hB,lifted_arc] using hγ
  have ht : 0 + R.u x y = 0 := by
    simp [R,disk_origin,Heights.u,Circulation.Form.unstableOrigin]
  have ho : OrdConnected Q.R.J := hJ.symm ▸ ordConnected_Icc
  obtain ⟨hν,ξ,hξ,hξ',hg⟩ := atlas_transfer B hp hk' Q R rfl rfl ho hx' hy' ht h₀ h₁ hm
    (fun u hu => (hT n l Q y hy' r hr.le hγ' u hu x hx').trans_lt hrd)
  refine ⟨hν,n,ξ,Nat.cast_nonneg _,hξ,hξ',?_,?_⟩
  · intro u hu v hv
    obtain ⟨γ,hg',h₂,h₃,h₄⟩ := hγ u (h₁ hu) v (h₁ hv)
    have h' := lifted_origin (inner_labels U hx) (inner_labels U hy)
    exact ⟨γ,hg',h₂.trans (congrArg (A.act n) ((h' u).2 (hτ u (h₁ hu))).symm),
      h₃.trans (congrArg (A.act n) ((h' v).2 (hτ v (h₁ hv))).symm),h₄⟩
  intro E hE
  have hg' := (hg E hE).2
  simp only [strong,A.zero] at hg'
  exact hg'

end Flows.Anosov.Visits
