import Flows.Billiards3D.Tiles.TileSplitIntegral
import Flows.Billiards3D.Rectangles.SmallPairFrame

/-! # TilePairIntegral -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.PairFrame
variable (F : PairFrame)

/-- The product of the projection factors
converts product surface measure to ordinary volume on the
pair of disks, up to a fixed positive finite normalization. -/
theorem disk_integral :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x * F.weight x ∂F.surfacePair) =
        c * ∫⁻ p in F.disks, f (F.read p) := by
  obtain ⟨a,ha,ha',hq⟩ := F.q.sphere_integral
  obtain ⟨b,hb,hb',hv⟩ := F.v.cap_integral
  refine ⟨a*b,mul_ne_zero ha hb,ENNReal.mul_ne_top ha' hb',fun f hf => ?_⟩
  let g := fun x : E3 × E3 => f x * ENNReal.ofReal ⟪F.v.v,x.2⟫
  have hg : Measurable g := hf.mul (by fun_prop)
  have hread : Measurable (fun p => f (F.read p)) := hf.comp F.continuous_read.measurable
  have hd : F.disks = ball (0:Plane) F.r ×ˢ ball (0:Plane) 1 := by
    ext p
    simp [disks]
  rw [F.split hf,hq F.o F.r F.pos _ (hg.lintegral_prod_right' (ν := area)),hd,
    Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hread.aemeasurable,
    mul_assoc,← lintegral_const_mul' _ _ hb']
  congr 1
  refine lintegral_congr fun p => ?_
  have ht := hv 1 zero_lt_one (fun v => f (F.q.graph F.r p + F.o,v))
    (hf.comp (measurable_const.prodMk measurable_id))
  simpa only [one_pow,ENNReal.ofReal_one,one_mul,one_smul,read,g] using ht

end Flows.Billiards3D.Section.PairFrame
