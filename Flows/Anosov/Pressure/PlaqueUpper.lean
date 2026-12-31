module

public import Flows.Anosov.Pressure.PlaqueNet
public import Flows.Anosov.Pressure.PlaqueLower

/-! # Uniform mass from the packing estimates -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Upper mass.
At each duration use a maximal separated set at half the covering radius. -/
theorem PackingUpper.mass (hu : PackingUpper C φ P δ (r/2) B) (hc : Translated C)
    (ha : 0 < a) (hr : 0 < r) (hD : D ∈ C) (p : ℝ) :
    D.leafMeasure ha φ P r (ball p δ) ≤ ENNReal.ofReal B := by
  classical
  rw [D.measure_eq ha measurableSet_ball]
  refine iSup_le fun T => ?_
  let t := max 0 T
  obtain ⟨F,hF,hs,h⟩ := hc.net hD (half_pos hr) p δ t
  let f := fun x : ℝ => (x,t)
  let S := f '' (↑F : Set ℝ)
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  have he : (D.family φ P r).Covers (ball p δ) T S := by
    refine ⟨(F.finite_toSet.image f).countable,?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact le_max_right _ _
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x (ball_subset_closedBall hx)
    exact mem_iUnion₂.mpr ⟨f y,mem_image_of_mem f hy,hxy.trans_lt (half_lt_self hr)⟩
  refine iInf_le_of_le ⟨S,he⟩ ?_
  let e : (↑F : Set ℝ) ≃ S := Equiv.Set.image f _ hi
  have hh := ENNReal.ofReal_le_ofReal (hu D hD p t (le_max_left _ _) F hF hs)
  rw [ENNReal.ofReal_sum_of_nonneg (f := D.weight φ P t) (fun _ _ => (exp_pos _).le),Finset.sum_subtype F
    (p := fun x => x ∈ F) (fun _ => Iff.rfl)] at hh
  change (∑' i : S, (D.family φ P r).cost i.val) ≤ _
  rw [← e.tsum_eq,tsum_fintype]
  exact hh

/-- Mass bounds at a prescribed covering radius.
The lower bound uses the closed interval of half the initial radius.
Both packing bounds concern the same separation. -/
theorem packing_masses (hc : Translated C) (ha : 0 < a) (hr : 0 < r) (hd : 0 < δ)
    (hf : HolderControl φ α K) (hα : 0 < α) (hb : 0 < B) (hl : 0 < c)
    (hu : PackingUpper C φ P r (r/2) B) (h : PackingLower C φ P (δ/2) (r/2) c) :
    ∃ l L, MassBounds C ha φ P r δ r l L := by
  refine ⟨ENNReal.ofReal (c / (exp (K / (a*α) * r^α) * B)), ENNReal.ofReal B,
    by positivity,ENNReal.ofReal_ne_top,fun D hD p => ⟨?_,hu.mass hc ha hr hD p⟩⟩
  exact (h.mass hu hc ha hf hα hb hD p).trans
    (measure_mono (closedBall_subset_ball (half_lt_self hd)))

end Flows.Anosov.Flow.LeafDistance
