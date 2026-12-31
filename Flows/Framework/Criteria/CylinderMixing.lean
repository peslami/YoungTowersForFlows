module

public import Flows.Framework.Criteria.CylinderBlend
public import Flows.Framework.Criteria.CylinderAtoms
public import Flows.Framework.Criteria.CylinderEndpointsAssembly
public import Flows.Framework.Criteria.OneBoxMixing

/-! # The single-box criterion from comparable displacement -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

namespace Cylinders
variable {r lam : ℝ} {width : List ι → ℝ}

variable {x : X} {p : ℕ → List ι} {κ t : ℝ}
variable {d : X → X → ℝ} {C c η K : ℝ} {m : Measure Y}
variable {E L : ℝ}
open scoped Classical
variable {w : List ι} {τ : List ι → Measure (Triple X)}

/-- Pairs inside a parent cylinder.
All atoms use the same third coordinate. Average their
displacement estimates with the retained exit masses. -/
theorem retained_pair (hm : m univ = 1) (hs : Sizes width lam)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ) (he : 0 < E) (hK : 0 < K)
    (hL : 1 ≤ L) (hl : E*((1-lam^κ)⁻¹*L^(-κ)) ≤ 1/2)
    (hex : ∀ v, T.ν (exitSet T width r v) ≤ ENNReal.ofReal E *
      ENNReal.ofReal ((r/width v)^κ) * T.ν (wordStrip T.F T.A v))
    (hw : r ≤ width w)
    (ha : ∀ v, wordStrip T.F T.A v ⊆ wordStrip T.F T.A w →
      r ≤ width v → width v ≤ L*r → ∃ τ, Atom T m width r η C c K w v τ) :
    ∃ σ, WordPair T m width r η C c (2*(E*K*(1-lam^κ)⁻¹)) w σ := by
  let _ := T.countable
  let _ : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  choose! μ hμ using ha
  let a := retained T width r L w
  obtain ⟨hM,hf⟩ := retained_mass hs hr hu hk he hL hl hex w hw
  have hp : (∑' i, a i) ≠ 0 := by
    obtain ⟨_,_,hh⟩ := T.word_comparison
    exact (pos_of_mul_pos_right ((hh w).1.trans_le hM) bot_le).ne'
  have hj (v) (hv : a v ≠ 0) : Atom T m width r η C c K w v (μ v) := by
    have hx : Eligible T width r w v ∧ width v ≤ L*r := by
      by_contra he'
      exact hv (by unfold a retained; rw [ite_eq_right he'])
    exact hμ v hx.1.1 hx.1.2 hx.2
  refine ⟨blend a μ,blend_mass hp hf (fun v hv => (hj v hv).mass),
    blend_ae (fun v hv => (hj v hv).factor),?_,?_,?_,?_⟩
  · intro A hA
    exact blend_endpoint hs hr hk he.le hK.le hex hM hp hf A _ fun v hv =>
      (hμ v hv.1.1 hv.1.2 hv.2).first A hA
  · intro A hA
    exact blend_endpoint hs hr hk he.le hK.le hex hM hp hf A _ fun v hv =>
      (hμ v hv.1.1 hv.1.2 hv.2).second A hA
  · exact blend_lower (measurable_displacement_test T.shift _) hp hf fun v hv => (hj v hv).lower
  intro z hz
  exact blend_ae fun v hv => (hj v hv).size z hz

/-- Displacement at every small scale.
Choose the truncation and the two displacement constants
before choosing the diameter threshold. -/
theorem Comparable.star (h : Comparable T m d width lam κ η C c) (hm : m univ = 1) :
    ∃ A b : ℝ, 0 < b ∧ F5Star T.B.shift T.ν m univ
      (Visits.fullFamily T.F T.mass).densities η A b (κ/2) := by
  obtain ⟨E,he,hex⟩ := h.exit_bound
  obtain ⟨L,hL,hl⟩ := truncation lam E h.exponent
  obtain ⟨a,ha,S,hS,hp,hd⟩ := h.separated
  obtain ⟨b,K,hb,hK,hτ⟩ := h.atoms hm hL hS hp ha hd
  let J := 2*(E*K*(1-lam^κ)⁻¹)
  have hj : 0 ≤ J := by
    have hh := sub_pos.mpr (Real.rpow_lt_one h.lower.le h.upper h.exponent)
    unfold J
    positivity
  refine ⟨max (C*L) (E*J*(1-lam^κ)⁻¹),b,hb,1,one_pos,?_⟩
  intro r hr hu _
  exact assemble h.sizes hr hu.le h.exponent he.le hj (hex r hr) fun w hw =>
    retained_pair hm h.sizes hr hu.le h.exponent he hK hL hl (hex r hr) hw (hτ r hr w hw)

/-- Proposition 4.3 (Mixing from comparable displacement).
The auxiliary distance enters only through comparisons on
cylinders and displacements. The visit weight is identically one. -/
theorem Comparable.mixing (V : T.Realization)
    (h : Comparable T V.stableMeasure d width lam κ η C c)
    (ht : T.ExponentialTail) (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d' : ℝ, 0 < P ∧ 0 < d' ∧ CorrelationRate ψ V.phaseMeasure ℝ a b P d' ∧
      CorrelationRate ψ V.phaseMeasure ℂ a b (4*P) d' := by
  obtain ⟨A,e,he,hstar⟩ := h.star V.stable_mass
  exact V.mixing_of_star (Visits.fullFamily T.F T.mass) MeasurableSet.univ
    (by rw [T.mass]; exact one_pos) h.holder he (half_pos h.exponent) hstar ht a b ha ha' hb hb'

end Cylinders
end
end Flows.Framework
