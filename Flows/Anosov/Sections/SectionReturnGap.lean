module

public import Flows.Anosov.Sections.SectionInitial

/-! # Time separation of returns -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

variable {R : Set M} {T t s ε : ℝ} {p q : M}

/-- Exclusion time and first positive return.
An exclusion time works for every starting point in the section.
The first positive return is stated only when it exists. -/
def Excludes (A : Flow M) (R : Set M) (T : ℝ) :=
  ∀ p ∈ R, ∀ s ∈ Ioc 0 T, A.act s p ∉ R

/-- First positive visit. -/
def FirstPositive (A : Flow M) (R : Set M) (p : M) (t : ℝ) :=
  0 < t ∧ A.act t p ∈ R ∧ ∀ s ∈ Ioo 0 t, A.act s p ∉ R

/-- An arbitrarily long exclusion time on the inner rectangle.
The bound holds for every subset of the enclosing square. -/
theorem exclude_rectangles (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) (T : ℝ) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a →
      ∀ U ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r), A.Excludes (disk b '' U) T := by
  obtain ⟨a,ha,h⟩ := square_exclusion hb h₀ hp T
  refine ⟨a,ha,?_⟩
  intro r hr hr' U hU
  have hi : disk b '' U ⊆ diskSquare b r :=
    image_mono (fun {_} hz => in_outer (hU hz).1 (hU hz).2)
  exact fun _ hx t ht hm => h r hr hr' _ (hi hx) t ht (hi hm)

/-- Separation of visits.
Both times refer to the same starting point, which may lie outside the section. -/
theorem Excludes.gap (h : A.Excludes R T)
    (hs : A.act s q ∈ R) (ht : A.act t q ∈ R) (hlt : s < t) : T < t-s := by
  by_contra! hh
  apply h _ hs _ ⟨sub_pos.mpr hlt,hh⟩
  rwa [A.add,sub_add_cancel]

/-- First returns on a whole stable plaque.
Each earlier visit of the second point would give a visit of the
first within the same time error. The two errors together fit in the gap. -/
theorem FirstPositive.transfer (hp : A.FirstPositive R p t) (hg : A.Excludes R T)
    (he : 2*ε ≤ T) (hs : 0 < s) (hq : A.act s q ∈ R) (hd : |s-t| ≤ ε)
    (h : ∀ u ∈ Ioo 0 s, A.act u q ∈ R →
      ∃ v > 0, A.act v p ∈ R ∧ |v-u| ≤ ε) :
    A.FirstPositive R q s := by
  refine ⟨hs,hq,?_⟩
  intro u hu hm
  have hu' := hg.gap hm hq hu.2
  obtain ⟨v,hv,hv',hw⟩ := h u hu hm
  exact hp.2.2 v ⟨hv,by linarith [(abs_le.mp hd).2,(abs_le.mp hw).2]⟩ hv'

/-- Exclusion of a boundary crossing.
A connected image that avoids the boundary and meets the closed
interval stays in its interior. -/
theorem interior_of_avoids {J : Set ℝ} (hj : IsClosed J) (hc : IsPreconnected J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) {y : ℝ} (hy : y ∈ J) (hfy : f y ∈ J)
    (h : ∀ v ∈ J, f v ∉ frontier J) : MapsTo f J (interior J) := by
  have hi (v) (hv : v ∈ J) (hm : f v ∈ J) : f v ∈ interior J := by
    by_contra hh
    exact h v hv ⟨subset_closure hm,hh⟩
  intro v hv
  apply hi v hv
  by_contra hn
  have hs : f '' J ⊆ interior J ∪ Jᶜ := by
    rintro _ ⟨w,hw,rfl⟩
    exact or_iff_not_imp_right.mpr (fun h' => hi w hw (not_not.mp h'))
  obtain ⟨z,_,hz,hz'⟩ := hc.image f hf _ _ isOpen_interior hj.isOpen_compl hs
    ⟨_,mem_image_of_mem _ hy,hi y hy hfy⟩ ⟨_,mem_image_of_mem _ hv,hn⟩
  exact hz' (interior_subset hz)

end Flows.Anosov.Flow
