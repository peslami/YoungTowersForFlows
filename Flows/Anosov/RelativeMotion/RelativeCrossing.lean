module

public import Flows.Anosov.RelativeMotion.RelativeLimit
public import Flows.Anosov.Passages.PassageAllPassages

/-! # Comparing two choices of itinerary -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U V : Box A} {p : M} {i n k : ℕ}

/-- Stable coefficient for a unit flight.
Read the derivative in the second coordinate. -/
def change (U V : Box A) (z : Coordinates) :=
  coefficient false (fderiv ℝ (flight A U.b V.b 1) z)

/-- Action on tangent vectors.
Identify the stable component of the image vector. -/
theorem change_apply {z : Coordinates} (hz : z ∈ U.overlap V) (v : Coordinates) :
    (fderiv ℝ (flight A U.b V.b 1) z v).1.2 = change U V z * v.1.2 := by
  have hd := U.overlap_domain V hz
  have hf := flight_diff U.adapted V.adapted hd
  obtain ⟨ha,hb,he⟩ := product U.adapted V.adapted hd
  unfold change
  rw [(coefficients hf he).2,projected hf ha hb he v]

/-- Derivative on the initial disk.
Read the iterated stable coordinate from the derivative of the flight. -/
theorem read_derivative {S : Itinerary A n} (hp : S.follows p) (hu : S.W 0 = U)
    (hi : i ≤ n) :
    coefficient false (fderiv ℝ (flight A U.b (S.W i).b i) (U.b p)) =
      deriv (coord S.g i) (U.b p).1.2 := by
  have h₀ := (hp.1 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero,A.zero,hu] at h₀
  have hd : U.b p ∈ domain A U.b (S.W i).b i := by
    refine ⟨U.b.map_source h₀,?_⟩
    change A.act i (U.b.symm (U.b p)) ∈ (S.W i).b.source
    rw [U.b.left_inv h₀]
    exact (hp.1 i hi).1
  have he := S.iterate hp hi
  rw [hu] at he
  exact (coefficients (flight_diff U.adapted (S.W i).adapted hd) he).2

/-- Switch of the terminal box.
Compare two tracked itineraries through a common point. -/
theorem crossing {S : Itinerary A n} {T : Itinerary A k}
    (hp : S.follows p) (hq : T.follows p) (hu : S.W 0 = U) (hv : T.W 0 = U)
    (hi : i ≤ n) (hj : i+1 ≤ k) :
    deriv (coord T.g (i+1)) (U.b p).1.2 =
      change (S.W i) (T.W (i+1)) ((S.W i).b (A.act i p)) *
        deriv (coord S.g i) (U.b p).1.2 := by
  have h₀ := (hp.1 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero,A.zero,hu] at h₀
  let F := flight A U.b (S.W i).b i
  let G := flight A (S.W i).b (T.W (i+1)).b 1
  have hd : U.b p ∈ domain A U.b (S.W i).b i := by
    refine ⟨U.b.map_source h₀,?_⟩
    change A.act i (U.b.symm (U.b p)) ∈ (S.W i).b.source
    rw [U.b.left_inv h₀]
    exact (hp.1 i hi).1
  have he : F (U.b p) = (S.W i).b (A.act i p) := by
    simp [F,flight,U.b.left_inv h₀]
  have hz : F (U.b p) ∈ (S.W i).overlap (T.W (i+1)) := by
    rw [he]
    refine ⟨_,⟨hp.1 i hi,?_⟩,rfl⟩
    rw [mem_preimage,A.add,add_comm (1:ℝ),← Nat.cast_succ]
    exact hq.1 _ hj
  have hf := flight_diff U.adapted (S.W i).adapted hd
  have hg := flight_diff (S.W i).adapted (T.W (i+1)).adapted
    ((S.W i).overlap_domain _ hz)
  have hh : flight A U.b (T.W (i+1)).b (↑(i+1 : ℕ)) =ᶠ[𝓝 (U.b p)] G ∘ F := by
    filter_upwards [(open_domain _ _ _ _).mem_nhds hd] with z hz'
    have hx : A.act i (U.b.symm z) ∈ (S.W i).b.source := hz'.2
    simp only [F,G,flight,Function.comp_apply,(S.W i).b.left_inv hx,A.add,
      Nat.cast_succ,add_comm (i:ℝ) 1]
  rw [← read_derivative hq hv hj,← read_derivative hp hu hi,hh.fderiv_eq,
    fderiv_comp _ hg hf,← he]
  exact change_apply hz _

end Flows.Anosov.Relative
