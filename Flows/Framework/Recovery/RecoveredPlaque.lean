module

public import Flows.Framework.Recovery.LocalizedSupport
public import Flows.Framework.Decay.SymbolicRecovery

/-! # Product profiles on coded unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}

/-- Uniform density bound.
One constant controls every future and symbolic past. -/
theorem density_absolute :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, |V.E.H x y| ≤ K := by
  obtain ⟨K,hk,he⟩ := V.E.bounds
  refine ⟨K,hk,fun x y => ?_⟩
  rw [abs_of_pos ((inv_pos.mpr hk).trans_le (he x y).1)]
  exact (he x y).2

/-- Admissible height factor.
The profile construction needs a measurable square-integrable
representative vanishing outside a bounded height interval. -/
def HeightFactor (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ MemLp f 2 volume ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ s, R ≤ |s| → f s = 0

/-- Existence of a product profile.
Multiply by the joint density at the given symbolic past.
The mass and the observation then use the future marginal. -/
theorem product_exists (y : (ℕ → ι)) (hf : HeightFactor f) :
    ∃ u : Profile X Y, u.past = V.π y ∧ ∀ x s, u.value x s = V.E.H x y * f s := by
  obtain ⟨hm,hi,R,hr,hs⟩ := hf
  obtain ⟨K,hk,he⟩ := V.density_absolute
  have hH : Measurable (fun p : X × ℝ => V.E.H p.1 y) :=
    V.E.measurable.comp (measurable_fst.prodMk measurable_const)
  refine ⟨⟨V.π y,fun x s => V.E.H x y * f s,hH.mul (hm.comp measurable_snd),
    R,K*‖hi.toLp f‖+1,hr,by positivity,fun x s h => by simp [hs s h],fun x => ?_⟩,
    rfl,fun _ _ => rfl⟩
  exact (height_of_memLp hi).scale ((mul_le_mul_of_nonneg_right (he x y)
    (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))

/-- Recovered plaque.
Use the product profile wherever the height factor qualifies.
The zero profile supplies a value on any exceptional pasts. -/
def recovered (y : (ℕ → ι)) (f : ℝ → ℝ) : Profile X Y := by
  classical
  exact if h : HeightFactor f then (V.product_exists y h).choose else
    ⟨V.π y,fun _ _ => 0,measurable_const,1,1,le_rfl,one_pos,fun _ _ _ => rfl,
      fun _ => by simp [HeightBound]⟩

/-- Product formula.
On a qualifying section the entire profile is specified pointwise. -/
theorem recovered_eq (y : (ℕ → ι)) (hf : HeightFactor f) :
    (V.recovered y f).past = V.π y ∧
      ∀ x s, (V.recovered y f).value x s = V.E.H x y * f s := by
  rw [recovered,dite_eq_left hf]
  exact (V.product_exists y hf).choose_spec

end
end Flows.Framework.YoungStructure.Realization
