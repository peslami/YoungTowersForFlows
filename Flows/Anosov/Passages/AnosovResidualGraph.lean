module

public import Flows.Anosov.Passages.PassageInverseFlight
public import Flows.Anosov.Passages.PassageTravelStep
public import Flows.Anosov.Passages.TransversePassageTransfer
public import Flows.Anosov.Visits.VisitsMeasuredBox

/-! # Transverse measure along a graph between two boxes -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set Metric Filter
open scoped Topology
open Flows.Anosov.Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c : Chart M} {T x y t a r : ℝ} {I J K : Set ℝ} {h : ℝ → ℝ}

/-- Stable coordinate on a connected graph.
The height can vary with the unstable label. -/
theorem stable_graph (hb : A.Adapted b) (hc : A.Adapted c) (hi : IsPreconnected I)
    (hh : ContinuousOn h I)
    (hd : ∀ x ∈ I, ((x,y),h x) ∈ domain A b c T) (ha : a ∈ I) (hx : x ∈ I) :
    (flight A b c T ((x,y),h x)).1.2 = (flight A b c T ((a,y),h a)).1.2 := by
  let g := fun z : I => ((z.val,y),h z.val)
  have hg : Continuous g := (continuous_subtype_val.prodMk continuous_const).prodMk
    (continuousOn_iff_continuous_domRestrict.mp hh)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hi
  have hm : IsLocallyConstant (fun z : I => (flight A b c T (g z)).1.2) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    obtain ⟨r,hr,hd'⟩ := Metric.mem_nhds_iff.mp
      ((open_domain A b c T).mem_nhds (show g z ∈ _ from hd _ z.property))
    filter_upwards [hg.continuousAt.eventually (ball_mem_nhds (g z) hr)] with w hw
    exact (labels hb hc (convex_ball _ _) hd' hw (mem_ball_self hr)).2 rfl
  exact hm.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨a,ha⟩

/-- A uniform open neighborhood of a compact graph. -/
theorem graph_margin (hi : IsCompact I) (hh : ContinuousOn h I)
    (hd : ∀ x ∈ I, ((x,y),h x) ∈ domain A b c T) :
    ∃ r > 0, ∀ x ∈ I, ball ((x,y),h x) r ⊆ domain A b c T := by
  let g := fun x => ((x,y),h x)
  have hg : ContinuousOn g I := (continuousOn_id.prodMk continuousOn_const).prodMk hh
  obtain ⟨r,hr,hs⟩ := (hi.image_of_continuousOn hg).exists_thickening_subset_open
    (open_domain A b c T) (image_subset_iff.mpr fun _ hx => hd _ hx)
  exact ⟨r,hr,fun _ hx => (ball_subset_thickening (mem_image_of_mem g hx) r).trans hs⟩

/-- Injectivity of the stable coordinate near one label.
Use the inverse change of charts inside one convex neighborhood. -/
theorem vertical_local (hb : A.Adapted b) (hc : A.Adapted c)
    (hd : ((a,y),t) ∈ domain A b c T) (hy : y ∈ interior J)
    (hz : (flight A b c T ((a,y),t)).1.2 ∈ interior K) (hr : 0 < r) :
    let G := fun v => (flight A b c T ((a,v),t)).1.2
    ∃ s > 0, s ≤ r ∧ ball y s ⊆ J ∧ MapsTo G (ball y s) K ∧
      ContinuousOn G (ball y s) ∧ InjOn G (ball y s) := by
  intro G
  let u := fun v : ℝ => ((a,v),t)
  let F := flight A b c T
  have hu : Continuous u := by unfold u; fun_prop
  have hf : ContinuousAt F (u y) := (flight_diff hb hc hd).continuousAt
  obtain ⟨d,hd',hi⟩ := Metric.mem_nhds_iff.mp ((open_domain A c b (-T)).mem_nhds
    (reverse_flight hd).1)
  have he : ∀ᶠ v in 𝓝 y, v ∈ J ∧ G v ∈ K ∧ u v ∈ domain A b c T ∧ F (u v) ∈ ball (F (u y)) d :=
    by
      have h₁ : ContinuousAt G y := (hf.comp hu.continuousAt).fst.snd
      have h₂ : ContinuousAt (F ∘ u) y := hf.comp hu.continuousAt
      filter_upwards [mem_interior_iff_mem_nhds.mp hy,h₁ (mem_interior_iff_mem_nhds.mp hz),
        hu.continuousAt ((open_domain A b c T).mem_nhds hd),h₂ (ball_mem_nhds _ hd')]
        with v hv hv' hd' hd''
      exact ⟨hv,hv',hd',hd''⟩
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp he
  have hw : ball y (min s r) ⊆ ball y s := ball_subset_ball (min_le_left _ _)
  refine ⟨min s r,lt_min hs hr,min_le_right _ _,fun _ hv => (h (hw hv)).1,
    fun _ hv => (h (hw hv)).2.1,?_,?_⟩
  · intro v hv
    have hc' := (flight_diff hb hc (h (hw hv)).2.2.1).continuousAt
    exact (hc'.comp hu.continuousAt).fst.snd.continuousWithinAt
  intro v hv w hw' he'
  have hv' := (h (hw hv)).2.2
  have hw'' := (h (hw hw')).2.2
  have heq := (labels hc hb (convex_ball _ _) hi hv'.2 hw''.2).2 he'
  rw [(reverse_flight hv'.1).2,(reverse_flight hw''.1).2] at heq
  exact heq

end

section
open Set MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Flow M} {μ : Measure M} {b e : Chart M} {m m' : Measure (ℝ × ℝ)}
    {D : Set (ℝ × ℝ)} {T r : ℝ} {F : ℝ × ℝ → ℝ × ℝ} {u h : ℝ × ℝ → ℝ}

/-- Invariant transverse mass for a strip above a graph.
The initial height is continuous on the chosen labels. The terminal
height may depend on both labels, with no bound on the elapsed time. -/
theorem graph_strip (hb : InBox μ b m) (he : InBox μ e m') (ht : MeasurePreserving (A.act T) μ μ)
    (hd : MeasurableSet D) (hm : MeasurableSet (F '' D)) (hi : InjOn F D)
    (hu : ContinuousOn u D) (hr : 0 < r)
    (hf : ∀ z ∈ D, ∀ t ∈ Ioo 0 r, (z,u z+t) ∈ b.target ∧
      A.act T (b.symm (z,u z+t)) ∈ e.source ∧
      e (A.act T (b.symm (z,u z+t))) = (F z,h z+t)) :
    m D = m' (F '' D) := by
  let g := fun w : Coordinates => (w.1,u w.1+w.2)
  let S := g '' (D ×ˢ Ioo 0 r)
  have hfst : MapsTo Prod.fst (D ×ˢ Ioo 0 r) D := fun _ hw => hw.1
  have hg : ContinuousOn g (D ×ˢ Ioo 0 r) :=
    continuousOn_fst.prodMk ((hu.comp continuousOn_fst hfst).add continuousOn_snd)
  have hin : Function.Injective g := by
    rintro ⟨x,t⟩ ⟨y,s⟩ he
    change (x,u x+t) = (y,u y+s) at he
    obtain ⟨rfl,hts⟩ := Prod.mk.inj he
    rw [add_left_cancel hts]
  have hS : MeasurableSet S :=
    (hd.prod measurableSet_Ioo).image_of_continuousOn_injOn hg hin.injOn
  have hs : S ⊆ b.target := by
    rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    exact (hf z hz t ht).1
  have h₀ : (m.prod volume) S = m D * ENNReal.ofReal r := by
    apply strip_mass m hS hd
    · intro z hz
      refine ⟨u z,?_⟩
      ext s
      constructor
      · rintro ⟨⟨w,t⟩,⟨_,ht⟩,heq⟩
        change (w,u w+t) = (z,s) at heq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        exact ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      intro h'
      exact ⟨(z,s-u z),⟨hz,sub_pos.mpr h'.1,by linarith [h'.2]⟩,
        Prod.ext rfl (add_sub_cancel _ _)⟩
    intro z hz
    apply eq_empty_of_forall_notMem
    rintro s ⟨⟨w,t⟩,⟨hw,_⟩,heq⟩
    have he : w = z := congrArg Prod.fst heq
    exact hz (he ▸ hw)
  let B := b.symm '' S
  obtain ⟨ha,hμ⟩ := image_act ht (image_meas b.symm hs hS)
  have hx : A.act T '' B ⊆ e.source := by
    rintro _ ⟨_,⟨_,⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩,rfl⟩,rfl⟩
    exact (hf z hz t ht).2.1
  let S' := e '' (A.act T '' B)
  have hS' : MeasurableSet S' := image_meas e hx ha
  have hy : ∀ y s, (y,s) ∈ S' ↔ ∃ z ∈ D, ∃ t ∈ Ioo 0 r, F z = y ∧ h z + t = s := by
    intro y s
    constructor
    · rintro ⟨_,⟨_,⟨_,⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩,rfl⟩,rfl⟩,hh⟩
      exact ⟨z,hz,t,ht,Prod.mk.inj ((hf z hz t ht).2.2.symm.trans hh)⟩
    rintro ⟨z,hz,t,ht,rfl,rfl⟩
    exact ⟨_,⟨_,⟨_,⟨(z,t),⟨hz,ht⟩,rfl⟩,rfl⟩,rfl⟩,(hf z hz t ht).2.2⟩
  have h₁ := he S' (image_subset_iff.mpr (fun _ hz => e.map_source (hx hz))) hS'
  have h₂ : e.symm '' S' = A.act T '' B := by
    unfold S'
    rw [image_image]
    exact EqOn.image_eq_self (fun _ hz => e.left_inv (hx hz))
  rw [h₂,hμ,shifted_strip m' hi hm hS' hy] at h₁
  have h₃ := hb _ hs hS
  rw [h₀] at h₃
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
    (h₃.symm.trans h₁)

end

section
open Set Metric MeasureTheory
open Flows.Anosov.Flow Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b c : Chart M} {T x y t a r v : ℝ} {I J K : Set ℝ} {h : ℝ → ℝ}

/-- Reading every point in the strip.
The terminal first label depends only on the initial first label.
Read the second at any chosen reference on the graph. -/
theorem strip_formula (hb : A.Adapted b) (hc : A.Adapted c) (hi : IsPreconnected I)
    (hh : ContinuousOn h I) (hr : 0 < r)
    (hd : ∀ x ∈ I, ball ((x,y),h x) r ⊆ domain A b c T)
    (ha : a ∈ I) (hx : x ∈ I) (hv : v ∈ ball y r) (ht : t ∈ Ioo 0 r) :
    let F := flight A b c T
    let w := ((x,v),h x+t)
    w ∈ domain A b c T ∧ F w =
      (((F ((x,y),h x)).1.1,(F ((a,v),h a)).1.2),(F ((x,v),h x)).2+t) := by
  intro F w
  have hg (z : ℝ) : ((z,v),h z) ∈ ball ((z,y),h z) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
    exact max_lt (max_lt hr hv) hr
  have hw : w ∈ ball ((x,y),h x) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self]
    refine max_lt (max_lt hr hv) ?_
    change dist (h x+t) (h x) < _
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ht.1]
    exact ht.2
  have he := labels hb hc (convex_ball _ _) (hd x hx) hw (hg x)
  have h₁ := (labels hb hc (convex_ball _ _) (hd x hx) hw (mem_ball_self hr)).1 rfl
  have h₂ := stable_graph hb hc hi hh (fun z hz => hd z hz (hg z)) ha hx
  have h₃ := height_change hb hc (convex_ball _ _) (hd x hx) hw (hg x) rfl
  change h x+t - (F w).2 = h x - (F ((x,v),h x)).2 at h₃
  exact ⟨hd x hx hw,Prod.ext (Prod.ext h₁ ((he.2 rfl).trans h₂)) (by linarith only [h₃])⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m m' : Measure (ℝ × ℝ)}

/-- Transport of all transverse masses on one common stable interval.
The graph may have any elapsed time in the new chart. No common
intermediate charts are required. -/
theorem graph_transfer (hb : A.Adapted b) (hc : A.Adapted c)
    (h₀ : InBox μ b m) (h₁ : InBox μ c m') (ht : MeasurePreserving (A.act T) μ μ)
    (hi : IsCompact I) (ho : IsPreconnected I) (ha : a ∈ I)
    (hh : ContinuousOn h I) (hd : ∀ x ∈ I, ((x,y),h x) ∈ domain A b c T)
    (hy : y ∈ closure (interior J)) (hz : (flight A b c T ((a,y),h a)).1.2 ∈ interior K)
    (hX : InjOn (fun x => (flight A b c T ((x,y),h x)).1.1) I) :
    let X := fun x => (flight A b c T ((x,y),h x)).1.1
    ∃ z, ∃ s > 0, ∃ R ⊆ K, MeasurableSet R ∧ ball z s ⊆ J ∧
      ∀ D ⊆ I, MeasurableSet D → m (D ×ˢ ball z s) = m' ((X '' D) ×ˢ R) := by
  intro X
  obtain ⟨r,hr,hdisk⟩ := graph_margin hi hh hd
  obtain ⟨d,hd',hle,_,hk₀,hg₀,hg₁⟩ := vertical_local hb hc (hd _ ha)
    (show y ∈ interior univ by simp) hz hr
  obtain ⟨z,hz',hw⟩ := Metric.mem_closure_iff.mp hy d hd'
  obtain ⟨s,hs,hJ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hz')
    (isOpen_ball.mem_nhds (mem_ball.mpr ((dist_comm z y).trans_lt hw) : z ∈ ball y d)))
  have hj : ball z s ⊆ J := hJ.trans inter_subset_left
  have hb' : ball z s ⊆ ball y d := hJ.trans inter_subset_right
  have hs' := hb'.trans (ball_subset_ball hle)
  have hk := hk₀.mono_left hb'
  have hg := hg₀.mono hb'
  have hg' := hg₁.mono hb'
  have hG := measurableSet_ball.image_of_continuousOn_injOn hg hg'
  refine ⟨z,s,hs,_,image_subset_iff.mpr hk,hG,hj,?_⟩
  intro D hD hm
  have hx : ContinuousOn X D := by
    have hq : ContinuousOn (fun z => ((z,y),h z)) D :=
      (continuousOn_id.prodMk continuousOn_const).prodMk (hh.mono hD)
    exact fun z hz => ((flight_diff hb hc (hd _ (hD hz))).continuousAt.comp_continuousWithinAt_of_eq
      (hq z hz) rfl).fst.fst
  rw [← prodMap_image_prod]
  refine graph_strip (u := fun z => h z.1) (h := fun z => (flight A b c T (z,h z.1)).2)
    h₀ h₁ ht (hm.prod measurableSet_ball) ?hm ?hi ?hc hr ?hf
  case hf =>
    rintro ⟨x,v⟩ ⟨hx,hv⟩ t ht
    obtain ⟨hw,he⟩ := strip_formula hb hc ho hh hr hdisk ha (hD hx) (hs' hv) ht
    exact ⟨hw.1,hw.2,he⟩
  · rw [prodMap_image_prod]
    exact (hm.image_of_continuousOn_injOn hx (hX.mono hD)).prod hG
  · intro z hz w hw he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (hX (hD hz.1) (hD hw.1) h₁) (hg' hz.2 hw.2 h₂)
  exact hh.comp continuousOn_fst (show MapsTo Prod.fst (D ×ˢ ball z s) I from
    fun _ hz => hD hz.1)

end

section
open Set Metric MeasureTheory
open Flows.Anosov.Flow Transverse Relative
open Passage (domain flight)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Flow M} {μ : Measure M} {U V : Passage.Box A} {T y a : ℝ}
    {I I' : Set ℝ} {h : ℝ → ℝ} {γ γ' : ℝ → M}

/-- The normalized measure comparison over an entire graph.
The stable width may depend on the segment and the elapsed time.
The two density ratios are independent of both. -/
theorem graph_comparison (B : MeasuredBox μ U) (B' : MeasuredBox μ V)
    (ht : MeasurePreserving (A.act T) μ μ)
    (hi : IsCompact I) (ho : IsPreconnected I) (ha : a ∈ I)
    (hh : ContinuousOn h I) (hd : ∀ x ∈ I, ((x,y),h x) ∈ domain A U.b V.b T)
    (hy : y ∈ labels U) (hz : (flight A U.b V.b T ((a,y),h a)).1.2 ∈ interior (labels V))
    (hq : I ⊆ labels U) (hq' : I' ⊆ labels V) (hm' : MeasurableSet I')
    (hp : 0 < B.ν.real I) (hg : ContinuousOn γ I) (hg' : ContinuousOn γ' I')
    (hX : InjOn (fun x => (flight A U.b V.b T ((x,y),h x)).1.1) I)
    (hx : (fun x => (flight A U.b V.b T ((x,y),h x)).1.1) '' I = I')
    (hf : ∀ x ∈ I, A.act T (γ x) = γ' (flight A U.b V.b T ((x,y),h x)).1.1) :
    ∀ E, MeasurableSet E →
      (B.c/B.C)*(B'.c/B'.C)*(arcMeasure B'.ν I' γ').real E ≤
        (arcMeasure B.ν I γ).real (A.act T ⁻¹' E) ∧
      (B'.c/B'.C)*(B.c/B.C)*(arcMeasure B.ν I γ).real (A.act T ⁻¹' E) ≤
        (arcMeasure B'.ν I' γ').real E := by
  have : IsFiniteMeasure B.ν := B.first
  have : IsFiniteMeasure B.σ := B.second
  have : IsFiniteMeasure B'.ν := B'.first
  have : IsFiniteMeasure B'.σ := B'.second
  have hy' : y ∈ closure (interior (labels U)) := by
    have hn : (interior (labels U)).Nonempty :=
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
    have ho' : OrdConnected (labels U) := (outer_origin U).first
    rw [(convex_iff_ordConnected.mpr ho').closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure hy
  obtain ⟨z,s,hs,R,hr,hm,hw,htrans⟩ := graph_transfer U.adapted V.adapted B.inside B'.inside
    ht hi ho ha hh hd hy' hz hX
  have hw' : 0 < B.σ.real (ball z s) := by
    obtain ⟨_,_,_,_,_,_,_,_,k⟩ := B.vertical
    have he : OrdConnected (ball z s) := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    exact (k _ _ he he Subset.rfl hw ⟨z,by rw [isOpen_ball.interior_eq]; exact mem_ball_self hs⟩).1
  have h₁ := (B.density.rectangle hq hw hi.measurableSet measurableSet_ball).1
  have h₂ := (B'.density.rectangle hq' hr hm' hm).2
  have he := htrans I Subset.rfl hi.measurableSet
  rw [hx] at he
  rw [show B.m.real (I ×ˢ ball z s) = B'.m.real (I' ×ˢ R) from congrArg ENNReal.toReal he] at h₁
  have h₃ : 0 < B'.C * (B'.ν.real I' * B'.σ.real R) :=
    (mul_pos B.density.lower (mul_pos hp hw')).trans_le (h₁.trans h₂)
  have hn : 0 < B'.ν.real I' * B'.σ.real R :=
    pos_of_mul_pos_right h₃ B'.density.upper.le
  have hp' := pos_of_mul_pos_left hn measureReal_nonneg
  have hs' := pos_of_mul_pos_right hn measureReal_nonneg
  intro E hE
  exact arc_comparison B.density B'.density hq hw hi.measurableSet measurableSet_ball hp hw' hg
    hq' hr hm' hm hp' hs' hg' ht.measurable hx hf
    (fun D hD hmD => congrArg ENNReal.toReal (htrans D hD hmD)) hE

end

end Flows.Anosov.Visits
