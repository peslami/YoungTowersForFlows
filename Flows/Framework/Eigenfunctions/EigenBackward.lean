module

public import Flows.Framework.Profiles.PastClocks
public import ErgodicTheory.Spectral.EigenIntegrability

/-! # The eigenfunction at unstable origins under inverse returns -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
open Past Tower
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {b : ℝ} {W : X → ℂ}

/-- Coefficient at the unstable origin.
Subtract the shift between the stable and unstable origins
from the height in the eigenfunction phase. -/
def correctedEigen (b : ℝ) (W : X → ℂ) (p : X × (ℕ → ι)) :=
  Complex.exp (↑(-b * T.B.shift p.1 (V.π p.2)) * Complex.I) * W p.1

/-- Measurable change of origin.
The symbolic past enters through its measurable projection. -/
theorem measurable_correctedEigen (b : ℝ) (hw : Measurable W) :
    Measurable (V.correctedEigen b W) := by
  have hs := T.shift.comp (measurable_fst.prodMk (V.measurable.comp measurable_snd))
  exact (((measurable_const.mul hs).complex_ofReal.mul measurable_const).cexp).mul
    (hw.comp measurable_fst)

/-- Preservation of the modulus.
The phase has unit modulus for every real shift. -/
theorem norm_correctedEigen (b : ℝ) (W : X → ℂ) (p : X × (ℕ → ι)) :
    ‖V.correctedEigen b W p‖ = ‖W p.1‖ := by
  rw [correctedEigen,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- Backward iteration at stable origins.
Invariance of the inverse return permits use of the base
equation at the preceding point. Add the stable return
times before changing origins. -/
theorem eigen_preceding
    (he : ∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x) (n : ℕ) :
    ∀ᵐ p ∂V.E.m, W p.1 = Complex.exp (↑(b*preceding (T := T) n p)*Complex.I) *
      W ((backward T.B)^[n] p).1 := by
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  induction n with
  | zero => exact Eventually.of_forall fun p => by simp [preceding,elapsed]
  | succ n ih =>
    filter_upwards [(hf.comp V.E.inverse_preserves).quasiMeasurePreserving.ae he,
      V.E.inverse_preserves.quasiMeasurePreserving.ae ih] with p hp hn
    change W (T.F (T.B.inverse (p.2 0) p.1)) =
      Complex.exp (↑(b*T.B.timeS (backward T.B p).1)*Complex.I) * W (backward T.B p).1 at hp
    rw [T.strips.right,hn] at hp
    unfold preceding at hp ⊢
    rw [elapsed,iterate_succ_apply,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
    exact hp

/-- Backward iteration at unstable origins.
The clock identity cancels the two endpoint shifts. At a fixed
past the remaining phase is the same for every future where
the return equation holds throughout the finite orbit. -/
theorem eigen_backward
    (he : ∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x) (n : ℕ) :
    ∀ᵐ p ∂V.E.m, V.correctedEigen b W p =
      Complex.exp (↑(b*elapsed tail V.previousTime n p.2)*Complex.I) *
        V.correctedEigen b W ((backward T.B)^[n] p) := by
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [V.eigen_preceding he n,hs.quasiMeasurePreserving.ae V.full] with p hp hg
  rw [correctedEigen,correctedEigen,hp,V.preceding_eq n p hg,← mul_assoc,← mul_assoc,
    ← Complex.exp_add,← Complex.exp_add,← add_mul,← add_mul,← Complex.ofReal_add,
    ← Complex.ofReal_add]
  congr 4
  ring

/-- Domination of the product of the marginals.
The positive lower bound on the joint density permits a
uniform comparison before and after inverse iteration. -/
theorem product_le_joint :
    ∃ K : ℝ, 0 < K ∧ T.ν.prod V.E.m.snd ≤ ENNReal.ofReal K • V.E.m := by
  obtain ⟨K,hK,h⟩ := V.E.bounds
  refine ⟨K,hK,?_⟩
  have hm : Measurable (fun p : X × (ℕ → ι) => ENNReal.ofReal (V.E.H p.1 p.2)) :=
    V.E.measurable.ennreal_ofReal
  conv_rhs => rw [V.E.joint,← withDensity_smul _ hm]
  refine le_trans withDensity_one.symm.le (withDensity_mono ?_)
  refine Eventually.of_forall fun p => ?_
  simpa only [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul hK.le,mul_comm K] using
    ENNReal.one_le_ofReal.mpr ((inv_le_iff_one_le_mul₀ hK).mp (h p.1 p.2).1)

/-- Common phase on the product measure.
Use the domination to take the future and the past against
their separate marginals in the backward identity. -/
theorem eigen_backward_prod
    (he : ∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x) (n : ℕ) :
    ∀ᵐ p ∂T.ν.prod V.E.m.snd, V.correctedEigen b W p =
      Complex.exp (↑(b*elapsed tail V.previousTime n p.2)*Complex.I) *
        V.correctedEigen b W ((backward T.B)^[n] p) := by
  obtain ⟨_,_,h⟩ := V.product_le_joint
  exact ae_mono h (Measure.smul_absolutelyContinuous.ae_le (V.eigen_backward he n))

end
end Flows.Framework.YoungStructure.Realization
