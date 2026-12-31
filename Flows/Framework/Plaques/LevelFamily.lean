module

public import Flows.Framework.Plaques.OpenLevel

/-! # A measurable family of delayed density profiles -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}

/-- Height slice. Joint measurability of the
flow gives measurability at a fixed origin. -/
theorem level_slice (hf : Measurable f) (y : ℕ → ι) (x : X) :
    Measurable (fun s => f (ψ.act s (T.u (x,V.π y)))) :=
  hf.comp (ψ.measurable.comp (measurable_id.prodMk measurable_const))

/-- Height estimate before weighting.
All pasts and futures use the same supremum bound. -/
theorem cut_bound (h : V.UnstableRegular f K α) (i : ℕ) (y : ℕ → ι) (x : X) :
    HeightBound (V.levelCut f i y x) K :=
  short_height (V.level_slice h.measurable y x) (fun _ => h.bound _)
    (by linarith [le_max_right (-V.previousTime y) (-(i:ℝ)-1)])

/-- Weighted height estimate. The bound does
not depend on the delay. -/
theorem level_bound (h : V.UnstableRegular f K α) (i : ℕ) (y : ℕ → ι) (x : X)
    (hl : |V.E.H x y| * K ≤ L) : HeightBound (V.levelValue f i y x) L :=
  ((V.cut_bound h i y x).scale hl).translated (V.level_ae f i y x)

/-- Fixed label. Restrict the joint function
to one delay and past. -/
theorem level_measurable (hf : Measurable f) (i : ℕ) (y : ℕ → ι) :
    Measurable (uncurry (V.levelValue f i y)) := by
  have hm : Measurable (fun p : X × ℝ => (((i,y),p.1),p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  change Measurable (fun p : X × ℝ => V.levelValue f i y p.1 p.2)
  simpa only [Function.comp_def] using (V.measurable_levelValue hf).comp hm

/-- Delayed profile family. Each label is a
delay and a past. No exceptional past is removed at this stage. -/
def levelFamily (h : V.UnstableRegular f K α) (hk : 0 < K) :
    ProfileFamily (ℕ × (ℕ → ι)) X Y where
  delay b := b.1
  profile b := {
    past := V.π b.2
    value := V.levelValue f b.1 b.2
    measurable := V.level_measurable h.measurable b.1 b.2
    bounded := by
      obtain ⟨L,hL,hl⟩ := V.E.bounds
      refine ⟨2,L*K,by norm_num,by positivity,V.level_support f b.1 b.2,fun x =>
        V.level_bound h b.1 b.2 x (mul_le_mul_of_nonneg_right ?_ hk.le)⟩
      rw [abs_of_pos ((inv_pos.mpr hL).trans_le (hl x b.2).1)]
      exact (hl x b.2).2 }
  nonneg b := Nat.cast_nonneg _
  clock := (measurable_of_countable (fun i : ℕ => (i : ℝ))).comp measurable_fst
  plaque := V.measurable.comp measurable_snd
  values := V.measurable_levelValue h.measurable

end
end Realization
end YoungStructure
end Flows.Framework
