import Flows.Billiards3D.LocalErgodicity.Invariant
import Flows.Billiards3D.LocalErgodicity.LocalErgodicity

/-! # Sampling on the collision measure at multiples of a fixed period -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Patch ChartFlux Table Hopf
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {n : ℕ} {A : Set (X)}

/-- The signed samples can be taken in any prescribed subsequence. -/
theorem sample_collision (hT : T.FiniteHorizon) (J : ℕ → ℕ) {W : ℕ → Set (X)}
    (hm : ∀ n, MeasurableSet (W n)) (hp : ∀ n, IsPeriodic (W n))
    (hs : (∑' n, T.mu (W n)ᶜ) ≠ ∞) :
    ∃ Y : Set (X), MeasurableSet Y ∧ (∀ᵐ x ∂T.mu, x ∈ Y) ∧
      ∀ w : Orbit T, w.col 0 ∈ Y → ∀ back : Bool, ∀ᶠ l in atTop, w.col (signedIndex back (J l)) ∈ W l := by
  let V (l : ℕ) := flow0 (-offset T) ⁻¹' W l
  have hv (l) : MeasurableSet (V l) := (hm l).preimage (continuous_flow0 _).measurable
  have hper (l) : IsPeriodic (V l) := by
    intro d x
    simp only [V,mem_preimage,flow0_tshift,hp l d]
  have he (l) : T.muFlat (offset T) (V l)ᶜ = T.mu (W l)ᶜ := by
    rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).map_apply]
    congr 1
    ext p
    simp only [V,mem_preimage,mem_compl_iff,flow0_flow0,add_neg_cancel,flow0_zero']
  have hg := sample_ae hT J hv hper (by simpa only [he] using hs)
  rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff] at hg
  refine ⟨flow0 (offset T) ⁻¹' sampleSet T J V,
    (sample_meas hT J hv).preimage (continuous_flow0 _).measurable,hg,?_⟩
  intro w hw back
  have hw' : w.atSection 0 ∈ sampleSet T J V := by rw [w.shifted hT];exact hw
  filter_upwards [hw'.2 back] with l hl
  rw [sectionIterate_eq hT,w.shifted hT,mem_preimage,flow0_flow0,add_neg_cancel,flow0_zero'] at hl
  exact hl

theorem sample_multiples (hn : 0 < n) {δ : ℕ → ℝ} (hδ : ∀ l, 0 < δ l) :
    ∃ J : ℕ → ℕ, ∀ D r : ℝ, 0 < D → 0 < r →
      ∀ᶠ l in atTop, D * exp (-r * (J l * n : ℕ)) < δ l := by
  obtain ⟨J,hJ⟩ := sample_times δ hδ
  refine ⟨J,fun D r hD hr => ?_⟩
  filter_upwards [hJ D (r*n) hD (by positivity)] with l hl
  rw [Nat.cast_mul,mul_comm ((J l:ℕ):ℝ),← mul_assoc,neg_mul]
  exact hl

/-- Membership on both half-orbits follows from one forward relation at every
centralized collision, without a measure-preserving map on the unrestricted lift. -/
theorem invariant_samples (hp : IsPeriodic A)
    (h : ∀ i : ℤ, let x := tshift (-(w.ball i).2) (w.col i)
      T.F^[n] x ∈ A ↔ x ∈ A) (back : Bool) (l : ℕ) :
    w.col (signedIndex back (l*n)) ∈ A ↔ w.col 0 ∈ A := by
  have step (i : ℤ) : w.col (i + n) ∈ A ↔ w.col i ∈ A := by
    simpa only [iterate_F_tshift,hp _,Orbit.iterate] using h i
  induction l with
  | zero => simp [signedIndex]
  | succ l ih =>
    refine Iff.trans ?_ ih
    cases back
    · simpa [signedIndex,Nat.succ_mul] using step ((l*n:ℕ):ℤ)
    · have eq : -(((l+1)*n:ℕ):ℤ) + n = -((l*n:ℕ):ℤ) := by
        rw [Nat.succ_mul,Nat.cast_add];omega
      have hh := (step (-(((l+1)*n:ℕ):ℤ))).symm
      rw [eq] at hh
      exact hh
end Flows.Billiards3D.Section.Polygon.Visibility
end
