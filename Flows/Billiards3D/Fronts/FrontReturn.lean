import Flows.Billiards3D.Fronts.FrontCharts

/-! # Measured descendants at a prescribed collision count -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {w : WParams} {k : ℕ} {C B : ℝ}
  {ℓ m : StdPair} {G : Coll}

/-- Integrated majorant. Integrate on each chart first.
Repeated pairs retain their own labels and their own functions. -/
def total (G : Coll) (f : G.ι → E2 → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (G.p i) * ∫⁻ u, f i u ∂(G.pair i).chartMeas

/-- A return with labels. Each child has a specified
ancestor, inverse chart and common physical duration. -/
structure Return (T : Table) (P : Params) (n : ℕ) (G H : Coll) where
  parent : H.ι → G.ι
  back : H.ι → E2 → E2
  time : H.ι → ℝ
  ancestor : ∀ j, T.IsAncestor P n (G.pair (parent j)) (H.pair j)
  descent : ∀ j, T.Descends P (G.pair (parent j)) (time j) (H.pair j)
  phase : ∀ j, ∀ v ∈ (H.pair j).D, (H.pair j).phase v =
    T.flow (time j) ((G.pair (parent j)).phase (back j v))
  chain : ∀ j, T.BackTo P n (back j) (G.pair (parent j)) (H.pair j)
  duration : ∀ j, time j ∈ Icc 0 ((n+1:ℝ) * P.τmax)
  clock : ∀ j, ∀ v ∈ (H.pair j).D,
    elapsed T P n (T.xf P.sf (G.pair (parent j)).toStdGraph (back j v)) +
    height T P (H.pair j) v = height T P (G.pair (parent j)) (back j v) + time j
  measurable : ∀ j, AEMeasurable (back j) (H.pair j).chartMeas
  image : ∀ i, (Measure.sum fun j : {j // parent j = i} =>
    ENNReal.ofReal (H.p j) • Measure.map (back j) (H.pair j).chartMeas) =
    ENNReal.ofReal (G.p i) • (G.pair i).chartMeas

/-- A measurable inverse on the projected chart after n returns. -/
theorem inverse_chart (hT : T.Adm P) (h : T.IsPair P ℓ) (n : ℕ) :
    ∃ D : E3 × E3 → E2, Measurable D ∧ ∀ u ∈ ℓ.D,
      D ((T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph u)) = u := by
  let f : ℓ.D → E3 × E3 := fun u => (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph u)
  have hi : Function.Injective f := by
    intro u v e
    exact Subtype.ext (h.eq_of_xf_eq hT u.property v.property
      (h.eq_of_iterate hT u.property v.property (k := n) e))
  have hf : Measurable f := by
    have hx : Measurable fun u : ℓ.D => T.xf P.sf ℓ.toStdGraph u :=
      (continuousOn_iff_continuous_domRestrict.mp (h.continuousOn_xf hT)).measurable
    have e : f = (T.Fbs P.sf)^[n] ∘ (fun u : ℓ.D => T.xf P.sf ℓ.toStdGraph u) :=
      funext fun u => (Table.iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos
        P.sf_lt_τmin (h.flat_point hT u.property).2.2.1 n).symm
    rw [e]
    exact (Table.measurable_Fbs.iterate n).comp hx
  have := h.std.isGen.graph.measurableSet.standardBorel
  exact ⟨Function.extend f Subtype.val (fun _ => 0),
    (hf.measurableEmbedding hi).measurable_extend measurable_subtype_coe measurable_const,
    fun u hu => hi.extend_apply _ _ ⟨u,hu⟩⟩

variable {H : Coll} {n : ℕ}

/-- Returns. -/
theorem returns (hT : T.Adm P) {A : ℕ → Coll} (he : T.Evolution P w k C A) (n : ℕ) :
    Nonempty (Return T P n (A 0) (A n)) := by
  have S := he.split 0 n
  rw [zero_add] at S
  obtain ⟨π,hπ,hm,_⟩ := S
  choose Y hY using fun j => (hπ j).chain hT (he.pairs 0 _) (he.pairs n _)
  choose t hdesc ht hu hc using fun j => ancestor_descent_clock hT (he.pairs 0 _) (he.pairs n _) (hπ j) (hY j)
  choose D hD hd using fun i => inverse_chart hT (he.pairs 0 i) n
  have eq (j) : Y j =ᵐ[((A n).pair j).chartMeas]
      D (π j) ∘ T.xf P.sf ((A n).pair j).toStdGraph := by
    filter_upwards [(he.pairs n j).std.isGen.ae_chartMeas] with v hv
    rw [Function.comp_apply,(hY j v hv).2.1, hd _ _ (hY j v hv).1]
  refine ⟨⟨π,Y,t,hπ,hdesc,fun j v hv => (hc j v hv).1,hY,fun j => ⟨ht j,hu j⟩,fun j v hv => (hc j v hv).2,
    fun j => ((hD _).comp_aemeasurable ((he.pairs n j).flatMeas_map hT).1).congr
      (eq j).symm,?_⟩⟩
  intro i
  have ha : AEMeasurable (T.Fb P.sf)^[n] (T.flatMeas P.sf ((A 0).pair i)) := by
    apply (Table.measurable_Fbs.iterate n).aemeasurable.congr
    filter_upwards [(he.pairs 0 i).ae_sigma hT] with x hx
    exact Table.iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx n
  have hb : AEMeasurable (T.Fb P.sf)^[n]
      (Measure.map (T.xf P.sf ((A 0).pair i).toStdGraph) ((A 0).pair i).chartMeas) :=
    ((he.pairs 0 i).flatMeas_map hT).2 ▸ ha
  have key := congrArg (Measure.map (D i)) (hm i)
  rw [Measure.map_sum (hD i).aemeasurable,Measure.map_smul _ (hD i).aemeasurable,
    (hD i).aemeasurable.map_map_of_aemeasurable ha,
    ((he.pairs 0 i).flatMeas_map hT).2,
    ((hD i).comp_aemeasurable hb).map_map_of_aemeasurable
      ((he.pairs 0 i).flatMeas_map hT).1] at key
  have re : (D i ∘ (T.Fb P.sf)^[n]) ∘ T.xf P.sf ((A 0).pair i).toStdGraph
      =ᵐ[((A 0).pair i).chartMeas] id :=
    (he.pairs 0 i).std.isGen.ae_chartMeas.mono (hd i)
  rw [Measure.map_congr re,Measure.map_id] at key
  rw [← key]
  apply congrArg Measure.sum
  funext j
  obtain ⟨j,rfl⟩ := j
  rw [Measure.map_smul _ (hD _).aemeasurable, ((he.pairs n j).flatMeas_map hT).2,
    (hD _).aemeasurable.map_map_of_aemeasurable ((he.pairs n j).flatMeas_map hT).1,
    Measure.map_congr (eq j)]

/-- Absolute continuity of a weighted pullback. -/
theorem Return.ac (S : Return T P n G H) (j : H.ι) :
    Measure.map (S.back j) (H.pair j).chartMeas ≪ (G.pair (S.parent j)).chartMeas := by
  apply (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (H.p_pos j)).ne').trans
  have h := Measure.le_sum (fun l : {l // S.parent l = S.parent j} =>
    ENNReal.ofReal (H.p l) • Measure.map (S.back l) (H.pair l).chartMeas) ⟨j,rfl⟩
  rw [S.image] at h
  exact (Measure.absolutelyContinuous_of_le h).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)

/-- Integrate. -/
theorem Return.integrate (S : Return T P n G H) (f : G.ι → E2 → ℝ≥0∞)
    (hf : ∀ i, AEMeasurable (f i) (G.pair i).chartMeas) :
    total H (fun j v => f (S.parent j) (S.back j v)) = total G f := by
  unfold total
  rw [← tsum_fiberwise _ S.parent]
  refine tsum_congr fun i => ?_
  have e := congrArg (fun μ => ∫⁻ u, f i u ∂μ) (S.image i)
  rw [lintegral_sum_measure,lintegral_smul_measure, smul_eq_mul] at e
  rw [← e]
  apply tsum_congr
  rintro ⟨j,rfl⟩
  rw [lintegral_smul_measure,smul_eq_mul,
    lintegral_map' ((hf _).mono_ac (S.ac j)) (S.measurable j)]

end Flows.Billiards3D.Front
