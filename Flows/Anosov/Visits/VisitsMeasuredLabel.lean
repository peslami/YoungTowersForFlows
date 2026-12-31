module

public import Flows.Anosov.Visits.VisitsAtlasTransfer

/-! # Uniform expansion at every reference label -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable {x y δ : ℝ}

/-- A short interval in the core.
Extend the unstable label slightly to the right. -/
theorem right_labels (hx : x ∈ ball (0:ℝ) U.r) (hd : 0 < δ) :
    ∃ b, x < b ∧ Icc x b ⊆ ball (0:ℝ) U.r ∧ Icc x b ⊆ ball x δ := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (isOpen_ball.mem_nhds hx) (ball_mem_nhds x hd)))
  exact ⟨b,hb,h.trans inter_subset_left,h.trans inter_subset_right⟩

/-- Identification of the initial arc.
Use the height and the lifted parametrization of the same point. -/
theorem lifted_origin (hx : x ∈ labels U) (hy : y ∈ labels U) (u : ℝ) :
    let R := disk_origin U hx hy
    R.u u y = arcTime U x y u ∧
      (((u,y),arcTime U x y u) ∈ U.b.target → R.oU u y = arc U x y u) := by
  intro R
  have h : R.u u y = arcTime U x y u := by
    simp [Heights.u,R,disk_origin,Circulation.Form.unstableOrigin,arcTime,advance,height,
      integral_x]
  refine ⟨h,?_⟩
  intro ht
  rw [Heights.oU,h]
  exact (U.adapted.2.2.2.1 _ _ ht).symm

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F : M → ℝ} {η H : ℝ}

/-- Expansion at each label.
Construct the measured pullbacks at all sufficiently large integer times. -/
theorem measured_at_label (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0)
    (hU : U ∈ P.s) (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r) :
    AtLabel (disk_origin U (inner_labels U hx) (inner_labels U hy)) (B U hU).ν F := by
  classical
  let R := disk_origin U (inner_labels U hx) (inner_labels U hy)
  obtain ⟨δ,hδ,hA⟩ := atlas_powers B hp he hμ hη hF hn
  obtain ⟨k,hk,hk'⟩ := atlas_ratio B
  obtain ⟨C,hC,hT⟩ := terminal_diameter P
  intro r hr
  let a := min r (δ/2/C)
  have ha : 0 < a := lt_min hr (by positivity)
  have had : C*a < δ := by
    have h : a ≤ δ/2/C := min_le_right _ _
    exact ((le_div_iff₀' hC).mp h).trans_lt (half_lt_self hδ)
  obtain ⟨ε,l,hε,hl,h⟩ := initial_arc P ha
  obtain ⟨b,hb,hi,hi'⟩ := right_labels hx hε
  obtain ⟨c,hc,hj,hj'⟩ := right_labels hy hε
  have hy' := left_mem_Icc.mpr hc.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h U hU x y b _ hb hy' hi hj hi' hj')
  choose! d hd g using hN
  refine ⟨AtlasFamily B δ l,k,fun n => Icc x (d n),hA l hl,hk,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn'
  obtain ⟨hd₀,hd₁⟩ := hd n hn'
  obtain ⟨T,S,hT',hI,hJ,hB,_,hL,hγ,_,hτ⟩ := g n hn'
  have hi₀ := (Icc_subset_Icc (le_refl x) hd₁).trans hi
  let Q : Band P n l := ⟨U,T,S,hT',x,d n,y,c,hd₀,hc,hI,hJ.ge,hi₀,hj,hL.final⟩
  have hx' := left_mem_Icc.mpr hd₀.le
  have hγ' : TerminalArc A (fun u => Q.R.point u y) (Icc Q.a Q.b) n a := by
    change TerminalArc A (fun u => T.point u y) (Icc x (d n)) n a
    simpa only [hB,lifted_arc] using hγ
  have ht : 0 + R.u x y = 0 := by
    simp [R,disk_origin,Heights.u,Circulation.Form.unstableOrigin]
  have ho : OrdConnected Q.R.J := hJ.symm ▸ ordConnected_Icc
  obtain ⟨hν,ξ,hξ,h₁,h₂⟩ := atlas_transfer B hp hk' Q R rfl rfl ho hx' hy' ht
    Ioo_subset_Icc_self Subset.rfl measurableSet_Icc
    (fun u hu => (hT n l Q y hy' a ha.le hγ' u hu x hx').trans_lt had)
  have hr' := lifted_origin (inner_labels U hx) (inner_labels U hy)
  refine ⟨hx',hi₀.trans (inner_labels U),measurableSet_Icc,hν,?_,?_,ξ,hξ,h₁,?_⟩
  · intro u hu
    erw [(hr' u).1]
    exact hτ u hu
  · intro u hu v hv
    obtain ⟨γ,hg,h₀,h₁',hl'⟩ := hγ u hu v hv
    exact ⟨γ,hg,h₀.trans (congrArg (A.act n) ((hr' u).2 (hτ u hu)).symm),
      h₁'.trans (congrArg (A.act n) ((hr' v).2 (hτ v hv)).symm),hl'.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  intro E hE
  have h₃ := (h₂ E hE).2
  simp only [strong,A.zero] at h₃
  exact h₃

end Flows.Anosov.Visits
