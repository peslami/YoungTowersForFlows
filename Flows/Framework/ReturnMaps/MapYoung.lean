module

public import Flows.Framework.ReturnMaps.MapPasts
public import Flows.Framework.Suspension.RectangleBounds
public import Flows.Framework.Towers.GroupedTimes

/-! # Grouped Young structures from symbolic section data -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
open scoped ENNReal
variable [Countable ι] [MeasurableSingletonClass ι]
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
open Topology
variable [MetricSpace M] [BorelSpace M] [TopologicalSpace.SeparableSpace M]
    {μ : Measure X} {q : ι → X → ℝ} {lam ζ K J c r L : ℝ} {k : ℕ}

/-- Assembly for signed clocks. Use the identity
coding of pasts before grouping. The distortion bound and the
shift bound are combined without changing the common exponent. -/
theorem young [MetricSpace X] (H : Alignment D.rectangle)
    (hx : BorelCoordinate X) (hm : μ univ = 1) (hs : μ.IsOpenPosMeasure)
    (g : StripLaw (branches H) q D.F D.rectangle.strip μ)
    (d : Past.Distortion (branches H) q lam ζ K) (hz : ζ ≤ 1) (hp : 1/2 ≤ lam)
    (hreg : ∀ x z y, |H.shift x y - H.shift z y| ≤ J * dist x z ^ ζ)
    (hi : Integrable H.timeS μ) (hk : 0 < k) (hc : 0 < c)
    (hls : ∀ x, c ≤ elapsed D.F H.timeS k x)
    (hlu : ∀ w : Fin k → ι, ∀ y, c ≤ (branches H).wordTime (List.ofFn w) y)
    (hr : 0 < r) (hr' : r < 1)
    (ht : TimeEstimates ψ H.stable H.unstable
      ⟨D.F^[k],elapsed D.F H.timeS k,⋃ w, blockStrip D.F D.rectangle.strip k w,
        c,hc,fun x _ => hls x⟩ r ζ L) :
    ∃ T : YoungStructure ψ X (ℕ → ι) (Fin k → ι),
      T.B = (branches H).block D.F k ∧ T.b = H.stable ∧ T.u = H.unstable ∧
      T.F = D.F^[k] ∧ T.A = blockStrip D.F D.rectangle.strip k ∧
      T.ν = μ ∧ T.ζ = ζ ∧ T.q = blockWeight (branches H) q k ∧
      ∀ a : ℝ, 0 < a → Integrable (fun x => Real.exp (a * H.timeS x)) μ →
        T.ExponentialTail := by
  let _ : Nonempty ι := ⟨H.y₀ 0⟩
  let _ : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  let _ := hs
  let _ := hx.2.1
  obtain ⟨E⟩ := g.exists_naturalExtension d hm
  let W : BlockData ψ X (ℕ → ι) ι := {
    phase_borel := inferInstance
    separable := inferInstance
    future := hx
    past := past_coordinate
    countable := inferInstance
    symbols := inferInstance
    B := branches H
    b := H.stable
    u := H.unstable
    stable_origin := H.measurable_origins.1
    unstable_origin := H.measurable_origins.2.1
    shift := H.measurable_origins.2.2
    bounded := ⟨_,fun x y => (H.bounds (x,y)).2.2⟩
    origin := H.origin
    A := D.rectangle.strip
    F := D.F
    timeS := H.clocks.1
    timeU := H.clocks.2
    stable := fun i => Measurable.of_eval fun j => by
      cases j with
      | zero => exact measurable_const
      | succ n => exact measurable_pi_apply n
    returnS := fun i x h y => (H.returns i x h y).1
    returnU := fun i x h y => (H.returns i x h y).2.1
    clock := fun i x h y => (H.returns i x h y).2.2
    lam := lam
    ζ := ζ
    C := max J K
    exponent := hz
    contract := fun i y v => (prepend_contract i y v).trans
      (mul_le_mul_of_nonneg_right hp dist_nonneg)
    regular := fun x z y => (hreg x z y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    ν := μ
    mass := hm
    support := hs
    q := q
    strips := g
    distortion := ⟨d.diameter,d.positive,d.factor,d.strict,d.exponent,
      d.constant.trans (le_max_right _ _),d.contracts,fun i x z => (d.logs i x z).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩
    integrable := hi
    start := H.y₀
    E := E
    coding := Eventually.of_forall fun a => ⟨a,past_limit H a H.y₀⟩ }
  let bounds := W.rectangleBounds hk hc (fun x _ => hls x) hlu hr hr' ht
  exact ⟨W.group hk bounds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun a ha h =>
    ⟨a/k,div_pos ha (by exact_mod_cast hk),elapsed_exponential g.invariant H.clocks.1 ha h hk⟩⟩

end MapSection
end Flows.Framework
