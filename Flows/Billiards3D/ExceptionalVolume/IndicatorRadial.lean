import Flows.Billiards3D.ExceptionalVolume.Indicator
import Flows.Billiards3D.TangentDirections.RadialMass

/-! # Fixed-scale transport and uniform decay from vanishing indicators -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {α K h k M ε : ℝ} {ι : Type*}
local notation "X" => E3 × E3
local notation "m" => T.muFlat (offset T)
variable {A : ℝ → Finset ι → (ι → Set (X)) → Prop} {n₀ : ℕ}

/-- No choice across the continuum of scales is used. For each sequence
of admissible families, the exceptional parameters may depend on the
sequence and the two tested obstacles. -/
theorem uniform_radial (hT : T.FiniteHorizon) (hk : 0 < k)
    {U : ℝ → Finset ι → (ι → Set (X)) → Set (X)}
    (hm : ∀ h I Q, A h I Q → MeasurableSet (U h I Q))
    (hv : ∀ (h : ℕ → ℝ) (S : ℕ → Finset ι) (W : ℕ → ι → Set (X)),
      Tendsto h atTop (𝓝[>] (0:ℝ)) → (∀ n, 0 < h n) → (∀ n, A (h n) (S n) (W n)) →
      ∀ i : Fin T.k, ∀ b : Label T, ∀ᵐ z ∂Radial.base, ∀ᶠ n in atTop,
        Radial.line b (k*h n) z ∉ testedLines T i b (k*h n) (U (h n) (S n) (W n))) :
    UniformSmall A fun h I Q => (m).real (flightBad T (k*h) ∩ U h I Q) := by
  obtain ⟨F,hf⟩ := restricted_flux hT
  apply uniform_of_rescaling (ν := Radial.base) (J := Finset.univ.sigma F)
  intro h S W ht hp ha
  let D (i : Fin T.k) (b : Label T) (n : ℕ) :=
    Radial.line b (k*h n) ⁻¹' testedLines T i b (k*h n) (U (h n) (S n) (W n))
  have hd (i b n) : MeasurableSet (D i b n) :=
    (testedLines_meas hT i b _ (hm _ _ _ (ha n))).preimage (Radial.line_meas b _)
  let C := ((T.cellMeasure univ)⁻¹).toReal * (2*k)
  refine ⟨fun j n => (D j.1 j.2 n).indicator (fun _ => C),‖C‖,?_,?_⟩
  · have ht' : Tendsto (fun n => k*h n) atTop (𝓝 (0:ℝ)) := by
      simpa using (tendsto_nhdsWithin_iff.mp ht).1.const_mul k
    have hb : 0 < min 1 ((offset T)^2) := lt_min one_pos (pow_pos (offset_pos hT) 2)
    have hr : ∀ᶠ n in atTop, ∀ i : Fin T.k, k*h n < T.radius i ^ 2 :=
      eventually_all.mpr fun i => ht'.eventually (gt_mem_nhds (pow_pos (T.radius_pos i) 2))
    filter_upwards [ht'.eventually (gt_mem_nhds hb),hr] with n hs hR
    exact scaled_flux_sum hT F (fun i b => D i b n) (fun i b => hd i b n)
      (hp n) hk (hf _ hs.le _ (hm _ _ _ (ha n)))
      (fun i b _ => Radial.rescaled hT i b (mul_pos hk (hp n)) (hR b.1) (hm _ _ _ (ha n)))
  intro j _
  refine ⟨fun n => (measurable_const.indicator (hd j.1 j.2 n)).aestronglyMeasurable,
    fun n => Eventually.of_forall (fun z => ?_),?_⟩
  · by_cases hz : z ∈ D j.1 j.2 n <;> simp [hz]
  exact (hv h S W ht hp ha j.1 j.2).mono fun z hz =>
    hz.mono fun n hn => indicator_of_notMem (show z ∉ D j.1 j.2 n from hn) _

end Flows.Billiards3D.Section.Polygon
end
