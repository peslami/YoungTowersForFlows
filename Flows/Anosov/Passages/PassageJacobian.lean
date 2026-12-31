module

public import Flows.Anosov.Passages.PassageBounds

/-! # Comparison with the flow Jacobian -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {b c : Chart M} {p : M} {T J : ℝ}
    {f g : ℝ → ℝ}

/-- Coordinate identity for the Jacobian.
Differentiate the scalar coordinate changes and use the area identity. -/
theorem Jacobian.coordinates (h : Jacobian A V T p J)
    (hb : A.Adapted b) (hp : p ∈ b.source) (hc : A.Adapted c) (hq : A.act T p ∈ c.source)
    (hf : DifferentiableAt ℝ f (b p).1.1) (hg : DifferentiableAt ℝ g (b p).1.2)
    (he : ∀ᶠ w in 𝓝 (b p), (flight A b c T w).1 = (f w.1.1,g w.1.2)) :
    |deriv f (b p).1.1 * deriv g (b p).1.2| * density V hc hq = J * density V hb hp := by
  apply h.eq hb hp hc hq
  · simpa using flight_deriv hb hp hc hq hf hg he (1,0)
  simpa using flight_deriv hb hp hc hq hf hg he (0,1)

/-- Comparison on a finite atlas.
Use common positive lower and upper bounds on the transverse densities. -/
theorem Reference.jacobian (h : Reference A V) (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ U ∈ s, ∀ W ∈ s,
    ∀ T J : ℝ, ∀ p ∈ U.outerBox, A.act T p ∈ W.outerBox → Jacobian A V T p J →
      ∀ f g : ℝ → ℝ, DifferentiableAt ℝ f (U.b p).1.1 → DifferentiableAt ℝ g (U.b p).1.2 →
      (∀ᶠ w in 𝓝 (U.b p), (flight A U.b W.b T w).1 = (f w.1.1,g w.1.2)) →
      |deriv f (U.b p).1.1 * deriv g (U.b p).1.2| ∈ Icc (l*J) (L*J) := by
  choose m K hm hK using h.bounds
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image s m hn
  obtain ⟨d,_,hd⟩ := Finset.exists_max_image s K hn
  let L := max 1 (K d)
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm' := hm a
  refine ⟨m a/L,L/m a,by positivity,by positivity,?_⟩
  intro U hu W hw T J p hp hq hj f g hf hg he
  have hs (B : Box A) (hB : B ∈ s) (q : M) (hx : q ∈ B.outerBox) :
      density V B.adapted hx.1 ∈ Icc (m a) L :=
    ⟨(ha B hB).trans (hK B q hx).1,
      (hK B q hx).2.trans ((hd B hB).trans (le_max_right _ _))⟩
  exact comparable hm' (hs U hu p hp) (hs W hw _ hq)
    (hj.coordinates U.adapted hp.1 W.adapted hq.1 hf hg he)

end Flows.Anosov.Passage
