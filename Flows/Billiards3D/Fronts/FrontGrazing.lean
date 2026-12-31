import Flows.Billiards3D.Collision.CollisionMass
import Flows.Billiards3D.Fronts.FrontCurvature
import Billiard3D.FirstEncounter.FirstMass

/-! # Boundary and tangency layers of a single front -/

open Billiard3D MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Collision
variable {T : Table} {P : Params} {ℓ : StdPair} {s : ℝ}

/-- Coefficient in the boundary layer estimate. -/
def layerCost (P : Params) := 8 * π * exp (P.c * (2 * P.δ) ^ P.γ)

/-- Positivity of the layer coefficient. -/
theorem layerCost_pos (P : Params) : 0 < layerCost P := by
  unfold layerCost
  positivity

/-- Boundary estimate for the normalized chart measure.
The layer uses distance to the complement of the open planar domain. -/
theorem boundary (h : P.IsStdPair ℓ) (hs : 0 < s) :
    ℓ.chartMeas (ℓ.layer s) ≤ ENNReal.ofReal (layerCost P*s*ℓ.bdry) := by
  rw [h.toIsGenStdPair.chartMeas_layer]
  exact ENNReal.ofReal_le_ofReal (h.layerMass_le hs)

/-- Uniform lower bound on the boundary.
A layer twice the chart radius contains the entire front. -/
theorem boundary_lower (h : P.IsStdPair ℓ) : 1 ≤ layerCost P*(2*P.δ)*ℓ.bdry := by
  let z := P.δ • dirU 0
  have hz : ‖z‖ = P.δ := by
    unfold z
    rw [norm_smul,norm_dirU,mul_one,Real.norm_eq_abs,abs_of_pos P.δ_pos]
  have hm : 1 ≤ ℓ.chartMeas (ℓ.layer (2*P.δ)) := by
    rw [← h.toIsGenStdPair.chartMeas_univ]
    apply measure_mono_ae
    filter_upwards [h.toIsGenStdPair.ae_chartMeas] with u hu
    refine fun _ => ⟨hu,(infDist_le_dist_of_mem (show z ∈ ℓ.Dᶜ from
      fun h' => (h.graph.norm_lt h').ne hz)).trans ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hz,h.graph.norm_lt hu])
  have hb := hm.trans (boundary h (mul_pos (by norm_num) P.δ_pos))
  exact ENNReal.one_le_ofReal.mp hb

/-- Grazing bound over the full interval of widths.
At large widths use the uniform boundary lower bound. The smaller
widths use the two-sided axial window of the tangency slab. -/
theorem grazing (h : T.Adm P) (ha : Small T P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ, T.IsPair P ℓ → ∀ s : ℝ, 0 < s → s ≤ 1 →
      T.flatMeas P.sf ℓ (Slab T P s) ≤ ENNReal.ofReal (C*s*ℓ.bdry) := by
  obtain ⟨K,hK,hb⟩ := pair_slab h ha
  let a := 3/4 * T.rmin^2
  have ha' : 0 < a := by unfold a; have := T.rmin_pos; positivity
  let c := layerCost P*(2*P.δ)
  have hc : 0 < c := mul_pos (layerCost_pos P) (mul_pos (by norm_num) P.δ_pos)
  refine ⟨max K (c/a),(div_pos hc ha').trans_le (le_max_right _ _),fun ℓ hp s hs hu => ?_⟩
  have hm := hp.std.isGen.toIsGenStdPair
  rcases le_total s a with hl|hl
  · exact (hb ℓ hp s hs hu hl).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
        hm.bdry_nonneg))
  have he : T.flatMeas P.sf ℓ univ = 1 := by
    rw [hp.flatMeas_apply h MeasurableSet.univ, preimage_univ, hm.chartMeas_univ]
  refine (measure_mono (subset_univ _)).trans (he.trans_le (ENNReal.one_le_ofReal.mpr ?_))
  apply (boundary_lower hp.std.toIsStdPair).trans
  exact mul_le_mul_of_nonneg_right ((div_mul_cancel₀ c ha'.ne').symm.trans_le
    (mul_le_mul (le_max_right _ _) hl ha'.le (hK.trans (le_max_left _ _)))) hm.bdry_nonneg

/-- For Lemma 22.4. Grazing strips on the original chart.
The chart point is read at the section following the last collision. -/
theorem chart_grazing (h : T.Adm P) (ha : Small T P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : StdPair, T.IsPair P ℓ → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ℓ.chartMeas (T.xf P.sf ℓ.toStdGraph ⁻¹' Slab T P s) ≤ ENNReal.ofReal (C*s*ℓ.bdry) := by
  obtain ⟨C,hC,hg⟩ := grazing h ha
  refine ⟨C,hC,fun ℓ hp s hs hu => ?_⟩
  rw [← hp.flatMeas_apply h slab_measurable]
  exact hg ℓ hp s hs hu

end Flows.Billiards3D.Front
