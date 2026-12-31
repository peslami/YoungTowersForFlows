import Flows.Billiards3D.Fronts.FrontReturn
import Flows.Billiards3D.Flow.Borel
import Billiard3D.Decay.SourceCollision

/-! # Physical transport with a separate elapsed time for each cut front -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {P : Params} {ℓ : StdPair} {G : Coll} {t : ℝ}

/-- Representation by timed descendants.
Pull each child back by its own physical duration before summation. -/
def Spread (T : Table) (ℓ : StdPair) (G : Coll) (s : G.ι → ℝ) : Prop :=
  ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
    (∑' i, ENNReal.ofReal (G.p i) *
      ∫⁻ x, f (act T (-s i) x) ∂(G.pair i).meas) = ∫⁻ x, f x ∂ℓ.meas

/-- Borel observation at negative time. -/
theorem measurable_act (T : Table) (t : ℝ) : Measurable (act T t) :=
  (act_meas T).comp (measurable_const.prodMk measurable_id)

/-- The chart before any steps. -/
theorem Spread.single (T : Table) (ℓ : StdPair) :
    Spread T ℓ (Coll.single ℓ) (fun _ => 0) := by
  intro f hf
  simp [Coll.single,positive T le_rfl,Table.flow_zero]

/-- Distribution of elapsed time over the cut.
The first step has a single time. Subsequent times depend on
both the child and the chosen descendant of the child. -/
theorem Spread.step (ha : T.Adm P) (h : T.IsPre P ℓ)
    (ht : T.IsStep P.toTableConst ℓ.toStdGraph t) (he : G.meas = ℓ.meas.map (T.flow t))
    (F : G.ι → Coll) (s : ∀ i, (F i).ι → ℝ)
    (hp : ∀ i j, T.IsPair P ((F i).pair j))
    (hs : ∀ i, Spread T (G.pair i) (F i) (s i)) :
    Spread T ℓ (G.bind F) (fun p => t + s p.1 p.2) := by
  intro f hf
  have hu := ht.aemeasurable_flow h.std.isGen
  have ht' : 0 ≤ t := by
    obtain ⟨i,z,hs'⟩ := ht
    exact P.sf_pos.le.trans hs'.le_t
  let g := f ∘ act T (-t)
  have hg := hf.comp (measurable_act T (-t))
  have hh : ∫⁻ x, g x ∂G.meas = ∫⁻ x, f x ∂ℓ.meas := by
    rw [he,lintegral_map' hg.aemeasurable hu]
    apply lintegral_congr_ae
    filter_upwards [h.std.toIsGenStdPair.ae_leaf] with x hx
    obtain ⟨v,hv,rfl⟩ := hx
    rw [Function.comp_apply,← positive T ht',add ha.const.finiteHorizon
      (h.mem_Omega ha hv),neg_add_cancel,positive T le_rfl,Table.flow_zero]
  rw [← hh,Coll.meas,lintegral_sum_measure]
  change (∑' p : Σ i, (F i).ι, ENNReal.ofReal (G.p p.1 * (F p.1).p p.2) *
    ∫⁻ x, f (act T (-(t + s p.1 p.2)) x) ∂((F p.1).pair p.2).meas) = _
  rw [tsum_sigma']
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure,smul_eq_mul,← hs i g hg,← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_mul (G.p_pos i).le,mul_assoc]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [(hp i j).std.toIsGenStdPair.ae_leaf] with x hx
  obtain ⟨v,hv,rfl⟩ := hx
  unfold g
  rw [Function.comp_apply,add ha.const.finiteHorizon
    ((hp i j).isPre.mem_Omega ha hv),neg_add]

end Flows.Billiards3D.Front
