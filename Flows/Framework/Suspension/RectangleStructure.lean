module

public import Flows.Framework.Suspension.RectangleBounds

/-! # From an invariant rectangle to a Young structure

First obtain the strip law and the coding from the invariant
rectangle. Then group the returns, using the estimates on the
longer clocks. The integral in the conclusion still runs between
the original stable origins.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] {ψ : BorelFlow M}
namespace RectangleLaw
variable [MeasurableSingletonClass ι] [Countable ι] [BorelSpace M]
    [TopologicalSpace.SeparableSpace M]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} {b u : X × Y → M} {C a K lam ζ J : ℝ}

/-- Lemma 2.6(ii) (Young structure and rectangle formula).
The original times are signed. The two positive lower bounds
and the orbit estimates apply to the grouped return. The formula
holds for every realization of the resulting Young structure. -/
theorem young (D : RectangleLaw B F A R μ ν m H)
    (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hμ : μ univ = 1) (hν : ν univ = 1) (hs : μ.IsOpenPosMeasure)
    (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p)
    (hK : 0 ≤ K) (hh : ∀ x x' y, |H (x,y) - H (x',y)| ≤ K * dist x x' ^ ζ)
    (h0 : 0 < lam) (h1 : lam < 1) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (hp : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v)
    (hb : Measurable b) (hv : Measurable u) (hm : Measurable (uncurry B.shift))
    (hbound : ∃ L : ℝ, ∀ x y, |B.shift x y| ≤ L)
    (hreg : ∀ x x' y, |B.shift x y - B.shift x' y| ≤ J * dist x x' ^ ζ)
    (ho : ∀ x y, b (x,y) = ψ.act (B.shift x y) (u (x,y)))
    (hts : Measurable B.timeS) (htu : ∀ i, Measurable (B.timeU i))
    (hrs : ∀ i x, x ∈ A i → ∀ y, ψ.act (B.timeS x) (b (x,y)) = b (F x,B.stable i y))
    (hru : ∀ i x, x ∈ A i → ∀ y, ψ.act (B.timeU i y) (u (x,y)) = u (F x,B.stable i y))
    (hclock : ∀ i x, x ∈ A i → ∀ y,
      B.timeS x = B.timeU i y + B.shift (F x) (B.stable i y) - B.shift x y)
    (hi : Integrable B.timeS μ) {k : ℕ} (hk : 0 < k) {c r L : ℝ} (hc : 0 < c)
    (hls : ∀ x ∈ ⋃ w, blockStrip F A k w, c ≤ elapsed F B.timeS k x)
    (hlu : ∀ w : Fin k → ι, ∀ y, c ≤ B.wordTime (List.ofFn w) y)
    (hr : 0 < r) (hr' : r < 1)
    (ht : TimeEstimates ψ b u
      ⟨F^[k],elapsed F B.timeS k,⋃ w, blockStrip F A k w,c,hc,hls⟩ r ζ L) :
    ∃ T : YoungStructure ψ X Y (Fin k → ι),
      T.B = B.block F k ∧ T.b = b ∧ T.u = u ∧ T.F = F^[k] ∧
      T.A = blockStrip F A k ∧ T.ν = μ ∧ T.ζ = ζ ∧
      T.q = blockWeight B (weight B ν H) k ∧
      0 < (∫ x, B.timeS x ∂μ) ∧
      ∀ V : T.Realization, MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m m ∧
        ∀ (g : M → ℝ) (L' : ℝ), Measurable g → (∀ p, |g p| ≤ L') →
          (∫ x, g x ∂V.phaseMeasure) =
            (∫ x, B.timeS x ∂μ)⁻¹ * ∫ p, ψ.segment g (b p) (B.timeS p.1) ∂m := by
  obtain ⟨g,d,⟨E⟩,hcode⟩ := D.extension hx hy hμ hν hs hu ha hl hK hh h0 h1 hz hf hp
  obtain ⟨π,_,hlim,_,_⟩ := hcode E
  obtain ⟨y,_⟩ := nonempty_of_measure_ne_zero (hν.trans_ne one_ne_zero)
  let P : BlockData ψ X Y ι := {
    phase_borel := inferInstance
    separable := inferInstance
    future := hx
    past := hy
    countable := inferInstance
    symbols := inferInstance
    B := B
    b := b
    u := u
    stable_origin := hb
    unstable_origin := hv
    shift := hm
    bounded := hbound
    origin := ho
    A := A
    F := F
    timeS := hts
    timeU := htu
    stable := D.past
    returnS := hrs
    returnU := hru
    clock := hclock
    lam := lam
    ζ := ζ
    C := max J (K / a)
    exponent := hz'
    contract := hp
    regular := fun x x' v => (hreg x x' v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    ν := μ
    mass := hμ
    support := hs
    q := weight B ν H
    strips := g
    distortion := ⟨d.diameter,d.positive,h0,h1,hz,d.constant.trans (le_max_right _ _),
      d.contracts,fun i x x' => (d.logs i x x').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩
    integrable := hi
    start := y
    E := E
    coding := hlim.mono fun v h => ⟨π v,h y⟩ }
  let bounds := P.rectangleBounds hk hc hls hlu hr hr' ht
  have hD : RectangleLaw P.B P.F P.A R P.ν ν m H := D
  refine ⟨P.group hk bounds,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun V => ?_⟩
  · obtain ⟨V⟩ := (P.group hk bounds).realize
    exact BlockData.rectangle_mean (D := P) hD V
  · exact ⟨BlockData.rectangle_projection (D := P) hD V,
      fun _ _ hg hL => BlockData.rectangle_integral (D := P) hD V hg hL⟩

end RectangleLaw
end Flows.Framework
