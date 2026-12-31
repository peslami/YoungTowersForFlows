module

public import Flows.Framework.Obstructions.ObstructionDisk
public import Flows.Framework.Obstructions.ObstructionCircle

/-! # Zeros of the renewal denominator -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {a : ℝ} {b : Option ℕ → ℝ} {d : ι → ℝ}

variable {T} {U : Set ℂ} {r : ℝ} (x₀ : X)

/-- Isolated zero at the origin.
The limiting denominator is one minus the constant
discarded in renewal. It cannot vanish on an open disk. -/
theorem isolated (h : Returns d b) (ht : Long T) (hd : ∀ i, T.c ≤ d i)
    (hr : 0 < r) (hu : ∀ n z, z ∈ Metric.ball (0 : ℂ) r → Close T (wave d b n z)) :
    denominator T x₀ (wave d b none 0) = 0 ∧
    ¬ ∀ᶠ z in 𝓝 0, denominator T x₀ (wave d b none z) = 0 := by
  constructor
  · have he : wave d b none 0 = fun _ => 1 := by funext i; simp [wave,parameter,h.zero]
    rw [he]
    exact (origin T x₀ 1).1
  intro he
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (he.and (Metric.ball_mem_nhds 0 hr))
  let z : ℂ := ↑(δ/2)
  have hz : 0 < z.re := by simpa [z] using half_pos hδ
  have hw : dist z 0 < δ := by
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨s,hs,hs',hv⟩ := right T hd b none hz
  exact nonzero x₀ ht (hu none z (hh hw).2) hv hs hs' (hh hw).1

/-- Zeros with nonvanishing numerator.
Choose a common neighborhood for the numerator first.
The frequencies can be required to exceed any prescribed bound. -/
theorem zeros (h : Returns d b) (ht : Long T) (hd : ∀ i, T.c ≤ d i)
    (hr : 0 < r) (hu : ∀ n z, z ∈ Metric.ball (0 : ℂ) r → Close T (wave d b n z))
    (hf : Family T (Metric.ball (0 : ℂ) r) (wave d b)) {A : Option ℕ → ℂ → ℂ}
    (hA : Regular (Metric.ball 0 r) A) (ha : A none 0 ≠ 0) (B : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (n : ℕ) (z : ℂ), B < b (some n) ∧ ‖z‖ < s ∧
      denominator T x₀ (wave d b (some n) z) = 0 ∧ A (some n) z ≠ 0 := by
  have hz := Metric.mem_ball_self (x := (0 : ℂ)) hr
  have he := (hA.joint _ hz).eventually (isOpen_ne.mem_nhds ha)
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp he
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hq
  have H := hf.denominator_regular ht hu x₀
  obtain ⟨h0,h₁⟩ := isolated x₀ h ht hd hr hu
  have hh' := circle_zero (D := fun n z => denominator T x₀ (wave d b (some n) z))
    Metric.isOpen_ball hz ((H.diff none).analyticOnNhd Metric.isOpen_ball) h0 h₁
    (.of_forall fun n => (H.diff (some n)).analyticOnNhd Metric.isOpen_ball)
    (H.uniform Metric.isOpen_ball) (lt_min hs hδ)
  obtain ⟨n,hn,hn',z,hl,hz'⟩ := (hp.and ((h.diverges.eventually (eventually_gt_atTop B)).and hh')).exists
  exact ⟨n,z,hn',(lt_min_iff.mp hl).1,hz',hh hn
    (hb (by rw [dist_zero_right]; exact (lt_min_iff.mp hl).2))⟩

end
end Flows.Framework.YoungStructure.Obstruction
