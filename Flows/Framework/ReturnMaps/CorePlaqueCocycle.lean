module

public import Flows.Framework.ReturnMaps.CorePlaqueLaw
public import Flows.Framework.ReturnMaps.HolonomyProduct

/-! # Forward itineraries and the holonomy identity after restriction -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.PlaqueJacobian
noncomputable section
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
    {ν : ι → Measure X} {J H : ι → X → ℝ}
namespace Core
variable (U : Core B F A μ) {S : Type*} {p : X × Y → S} {f : S → S} {l : ι → ℕ}

/-- Restricted chart.
Compose with inclusion in the future coordinate and keep the past. -/
theorem measurable_chart [MeasurableSpace Y] [MeasurableSpace S] (hp : Measurable p) :
    Measurable (U.chart p) :=
  hp.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

/-- Section hits.
The restricted chart uses the original return lengths. -/
theorem chart_hits
    (h : ∀ i x, x ∈ A i → ∀ y, f^[l i] (p (x,y)) = p (F x,B.stable i y)) :
    ∀ i x, x ∈ U.strip i → ∀ y,
      f^[l i] (U.chart p (x,y)) = U.chart p (U.shift x,U.branches.stable i y) :=
  fun i x hx y => h i x.val hx y

/-- Original future.
The inclusion of the retained domain takes values in the original
domain of infinite returns. -/
def original (x : futures U.shift U.strip) : futures F A := ⟨x.val.val,U.inside x.val.property⟩

/-- Forward iterates.
The projection commutes with any fixed number of forward returns. -/
theorem iterate_original (x : futures U.shift U.strip) (n : ℕ) :
    futures.shift^[n] (U.original x) = U.original (futures.shift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; rfl

/-- Same strip.
Uniqueness on the retained domain gives agreement for the two label choices. -/
theorem label_original (x : futures U.shift U.strip) :
    futures.label (U.original x) = futures.label x :=
  (U.unique x.val.val x.val.property).unique (futures.inside _) (futures.inside x)

/-- Same stable coordinate.
Both products use the same stable branch at each return. -/
theorem along_original (x : futures U.shift U.strip) (y : Y) (n : ℕ) :
    along B.stable (U.original x) y n = along B.stable x y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [along,along,U.iterate_original,U.label_original,ih]

/-- Restricted holonomy cocycle.
The logarithmic identities and the two distortion estimates retain
their constants. The original cocycle can come from the product criterion. -/
theorem cocycle {J : ι → X → Y → ℝ} {H : Y → Y → X → ℝ} {K β : ℝ}
    (h : Cocycle F A B.stable J H K β) :
    Cocycle U.shift U.strip U.branches.stable (fun i x => J i x.val)
      (fun y v x => H y v x.val) K β where
  constant := h.constant
  positive := h.positive
  strict := h.strict
  step x y v := by
    have he := h.step (U.original x) y v
    rw [U.label_original] at he
    exact he
  stable x y v j := by
    have he := h.stable (U.original x) y v j
    rw [U.iterate_original,U.along_original,U.along_original] at he
    exact he
  unstable x z n hn ha y := by
    have he := h.unstable (U.original x) (U.original z) n hn (fun j hj => by
      rw [U.iterate_original,U.iterate_original,U.label_original,U.label_original]
      exact ha j hj) y
    rw [U.label_original,U.label_original] at he
    exact he

end Core
end
end Flows.Framework.PlaqueJacobian
