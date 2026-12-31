module

public import Flows.Anosov.Passages.PassageItinerary

/-! # Iterated derivatives and the volume change -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {n i : ℕ} {p : M} {z : Coordinates}

/-- Differentiability by restriction.
Recover scalar derivatives along coordinate lines. -/
theorem scalar_diff {F : Coordinates → Coordinates} {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ F z)
    (he : ∀ᶠ w in 𝓝 z, (F w).1 = (f w.1.1,g w.1.2)) :
    DifferentiableAt ℝ f z.1.1 ∧ DifferentiableAt ℝ g z.1.2 := by
  have hx : DifferentiableAt ℝ (fun x : ℝ => ((x,z.1.2),z.2)) z.1.1 := by fun_prop
  have hy : DifferentiableAt ℝ (fun y : ℝ => ((z.1.1,y),z.2)) z.1.2 := by fun_prop
  constructor
  · apply ((hf.comp z.1.1 hx).fst.fst).congr_of_eventuallyEq
    filter_upwards [hx.continuousAt.eventually he] with x h
    exact (congrArg Prod.fst h).symm
  apply ((hf.comp z.1.2 hy).fst.snd).congr_of_eventuallyEq
  filter_upwards [hy.continuousAt.eventually he] with y h
  exact (congrArg Prod.snd h).symm

/-- Differentiability of compositions.
Use the local representation for the whole iterate. -/
theorem Itinerary.diff (S : Itinerary A n) (hp : S.follows p) (hi : i ≤ n) :
    DifferentiableAt ℝ (coord S.f i) ((S.W 0).b p).1.1 ∧
    DifferentiableAt ℝ (coord S.g i) ((S.W 0).b p).1.2 := by
  have h₀ := (hp.1 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero,A.zero] at h₀
  have hd : (S.W 0).b p ∈ domain A (S.W 0).b (S.W i).b i := by
    refine ⟨(S.W 0).b.map_source h₀,?_⟩
    change A.act i ((S.W 0).b.symm ((S.W 0).b p)) ∈ (S.W i).b.source
    rw [(S.W 0).b.left_inv h₀]
    exact (hp.1 i hi).1
  exact scalar_diff (flight_diff (S.W 0).adapted (S.W i).adapted hd) (S.iterate hp hi)

/-- Iterated Jacobian comparison.
Use the full time interval to avoid multiplying comparison constants. -/
theorem Reference.iterated (h : Reference A V) (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ n (S : Itinerary A n), (∀ i ≤ n, S.W i ∈ s) →
      ∀ p, S.follows p → ∀ i ≤ n, ∃ J : ℝ, Jacobian A V i p J ∧ 0 < J ∧
        |deriv (coord S.f i) ((S.W 0).b p).1.1 * deriv (coord S.g i) ((S.W 0).b p).1.2| ∈
          Icc (l*J) (L*J) := by
  obtain ⟨l,L,hl,hL,hb⟩ := h.jacobian s hn
  refine ⟨l,L,hl,hL,?_⟩
  intro n S hw p hp i hi
  have h₀ := hp.1 0 (Nat.zero_le _)
  rw [Nat.cast_zero,A.zero] at h₀
  obtain ⟨hf,hg⟩ := S.diff hp hi
  obtain ⟨J,hj,_⟩ := h.exists_jacobian p i
  exact ⟨J,hj,h.positive hj,hb _ (hw 0 (Nat.zero_le _)) _ (hw i hi) i J _ h₀
    (hp.1 i hi) hj _ _ hf hg (S.iterate hp hi)⟩

end Flows.Anosov.Passage
