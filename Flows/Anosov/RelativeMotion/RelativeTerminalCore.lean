module

public import Flows.Anosov.RelativeMotion.ScalesEndCharts
public import Flows.Anosov.RelativeMotion.RelativeRealize

/-! # Landing inside the terminal disk -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {n : ℕ} {r : ℝ}

/-- Terminal labels.
Read both terminal intervals in the open core. -/
theorem in_terminal {S : Itinerary A n} {R : Slice U n r}
    (h₀ : S.W 0 = U)
    (hf : ∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y))
    (hc : ∀ x ∈ R.I, ∀ y ∈ R.J, A.act n (R.point x y) ∈ (S.W n).core) :
    coord S.f n '' R.I ⊆ ball (0:ℝ) (S.W n).r ∧
    coord S.g n '' R.J ⊆ ball (0:ℝ) (S.W n).r := by
  have h (x) (hx : x ∈ R.I) (y) (hy : y ∈ R.J) :
      coord S.f n x ∈ ball (0:ℝ) (S.W n).r ∧ coord S.g n y ∈ ball (0:ℝ) (S.W n).r := by
    have he := S.read (hf _ hx _ hy) le_rfl
    rw [h₀,R.labels _ hx _ hy] at he
    have hi := (hc x hx y hy).2
    change (S.W n).b _ ∈ ball (0:Coordinates) _ at hi
    rw [mem_ball,Prod.dist_eq,he,Prod.dist_eq,max_lt_iff,max_lt_iff] at hi
    exact hi.1
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx _ R.hy).1
  rintro _ ⟨y,hy,rfl⟩
  exact (h _ R.hx y hy).2

/-- Common arrival disk.
Use the Lebesgue number for the open cores. -/
theorem Parameters.inner_tracks (P : Parameters A) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s, ∀ n : ℕ, 0 < n →
    ∀ R : Slice U n r, (U.b (R.point R.x₀ R.y₀)).2 = 0 →
    ∃ S : Itinerary A n, (widen R hr).Tracks P.s S ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y)) ∧
      coord S.f n '' R.I ⊆ ball (0:ℝ) (S.W n).r ∧
      coord S.g n '' R.J ⊆ ball (0:ℝ) (S.W n).r := by
  let := A.compact
  have hc : (univ : Set M) ⊆ ⋃ V : P.s, V.val.core := by
    intro x _
    obtain ⟨V,hV,hx⟩ := P.cover x
    exact mem_iUnion.mpr ⟨⟨V,hV⟩,hx⟩
  obtain ⟨δ,hδ,hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun V : P.s => V.val.toWindow.open_core) hc
  obtain ⟨a,ha,h⟩ := close_slices P.s P.nonempty P.cover hδ
  obtain ⟨b,hb,hb',ht⟩ := end_tracks P
  refine ⟨min a b,lt_min ha hb,(min_le_right _ _).trans hb',?_⟩
  intro U hu n hn R hz
  obtain ⟨V,hV⟩ := hl _ (mem_univ (A.act n (R.point R.x₀ R.y₀)))
  obtain ⟨S,hS,he,hf⟩ := ht U hu V.val V.property n (widen R (min_le_right _ _))
    hz (hV (mem_ball_self hδ)) (fun e => (hn.ne' e).elim)
  have hm : Close R δ := h U hu n (widen R (min_le_left _ _)) hz
  exact ⟨S,hS,hf,in_terminal (R := R) hS.1 hf
    (fun x hx y hy => by rw [he]; exact hV (hm x hx y hy n le_rfl).1)⟩

end Flows.Anosov.Relative
