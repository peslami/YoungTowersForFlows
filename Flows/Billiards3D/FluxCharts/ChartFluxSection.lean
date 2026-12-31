import Flows.Billiards3D.FluxCharts.ChartFluxOut
import Flows.Billiards3D.Endpoints.Bilateral

/-! # Periodic saturation and representatives on the shifted collision section -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}
variable {T : Table} {V : Set (Plane × Plane)} {e : ℝ}
local notation "X" => E3 × E3
open Table

/-- All copies of a single shifted chart image. -/
def box (T : Table) (i : Fin T.k) (F G : Frame) (V : Set (Plane × Plane)) :=
  ⋃ v : Fin 3 → ℤ, tshift v '' (flow0 (offset T) '' (pair F G (T.ctr i 0) (T.radius i) '' V))

theorem shift_emb (t : ℝ) : MeasurableEmbedding (flow0 t : (X) → (X)) := by
  apply (continuous_flow0 t).measurable.measurableEmbedding
  intro x y h
  simpa only [flow0_flow0,add_neg_cancel,flow0_zero'] using congrArg (flow0 (-t)) h

theorem lattice_emb (v : Fin 3 → ℤ) : MeasurableEmbedding (tshift v) := by
  have hm : Continuous (tshift v) := by unfold tshift; fun_prop
  apply hm.measurable.measurableEmbedding
  intro x y h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (show x.2 = y.2 from
    (congrArg Prod.snd h : (tshift v x).2 = (tshift v y).2))

theorem box_meas (T : Table) (i : Fin T.k) (F G : Frame) (hv : MeasurableSet V) :
    MeasurableSet (box T i F G V) :=
  MeasurableSet.iUnion fun v => (lattice_emb v).measurableSet_image'
    ((shift_emb _).measurableSet_image' ((pair_emb F G (T.radius_pos i)).measurableSet_image' hv))

theorem box_periodic (T : Table) (i : Fin T.k) (F G : Frame) (V : Set (Plane × Plane)) :
    IsPeriodic (box T i F G V) := by
  have add (a b : Fin 3 → ℤ) (x : X) : tshift a (tshift b x) = tshift (b+a) x := by
    simp only [tshift,lattice_add,add_assoc]
  intro v x
  simp only [box,mem_iUnion,mem_image]
  constructor
  · rintro ⟨w,y,hy,he⟩
    refine ⟨w-v,y,hy,(lattice_emb v).injective ?_⟩
    rwa [add,sub_add_cancel]
  rintro ⟨w,y,hy,rfl⟩
  exact ⟨w+v,y,hy,(add v w y).symm⟩

theorem lifted (i : Fin T.k) (x : Plane × Plane) (v : Fin 3 → ℤ) :
    tshift v (pair F G (T.ctr i 0) (T.radius i) x) ∈ T.onO (i,v) := by
  change ‖T.ctr i 0 + T.radius i • cap F x.1 + lattice v - T.ctr i v‖ = T.radius i
  have ht := T.tshift_sub_ctr v (T.ctr i 0 + T.radius i • cap F x.1) i 0
  rw [zero_add] at ht
  rw [ht,add_sub_cancel_left,norm_smul,cap_unit,mul_one,Real.norm_eq_abs,abs_of_pos (T.radius_pos i)]

theorem box_iff {x : X} (i j : Fin T.k) (hx : x ∈ T.onO (j,0)) :
    flow0 (offset T) x ∈ box T i F G V ↔
      j = i ∧ x ∈ pair F G (T.ctr i 0) (T.radius i) '' V := by
  constructor
  · intro hy
    obtain ⟨v,_,⟨_,⟨u,hu,rfl⟩,rfl⟩,hv⟩ := mem_iUnion.mp hy
    rw [← flow0_tshift] at hv
    have eq := (shift_emb _).injective hv
    have ht := lifted (T := T) F G i u v
    rw [eq] at ht
    have h := onO_unique hx ht
    have hv0 : v = 0 := (congrArg Prod.snd h).symm
    refine ⟨congrArg Prod.fst h, u,hu,?_⟩
    simpa [hv0,tshift,lattice_zero] using eq
  rintro ⟨_,hy⟩
  exact mem_iUnion.mpr ⟨0,_,⟨x,hy,rfl⟩,by simp [tshift,lattice_zero]⟩

theorem box_ae (hT : T.FiniteHorizon) (i : Fin T.k) (V : Set (Plane × Plane)) :
    ∀ᵐ x ∂T.muFlat (offset T), x ∈ box T i F G V →
      ∃ u ∈ V, ∃ w : Orbit T, w.ball 0 = (i,0) ∧ w.col 0 = pair F G (T.ctr i 0) (T.radius i) u ∧
        w.atSection 0 = x := by
  have hc : ∀ᵐ x ∂T.mu, ∃ j, x ∈ T.onO (j,0) := by
    refine Measure.ae_smul_measure ?_ _
    rw [cellMeasure,Measure.ae_sum_iff]
    exact fun j => (ae_outO (j,0)).mono fun _ hx => ⟨j,hx.2⟩
  rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff]
  filter_upwards [ae_orbit hT,hc] with x hx hc' hv
  obtain ⟨j,hj⟩ := hc'
  obtain ⟨rfl,u,hu,he⟩ := (box_iff F G i j hj).mp hv
  obtain ⟨w,rfl⟩ := hx
  exact ⟨u,hu,w,Table.obstacle_unique (w.sphere 0) hj,he.symm,w.shifted hT 0⟩

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
