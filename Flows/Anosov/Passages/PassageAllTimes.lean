module

public import Flows.Anosov.Passages.PassageTimeModulus

/-! # All itineraries in the chosen atlas -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η : ℝ}

section
open Itinerary
variable {n i : ℕ} (S : Itinerary A n)

/-- Realized labels.
Require that a point following the itinerary attains the given label at the specified step. -/
def Itinerary.realized (i : ℕ) := {y : ℝ × ℝ | ∃ p, S.follows p ∧ ((S.W i).b (A.act i p)).1 = y}

/-- Membership in the overlap.
Read the actual flight height of a representative orbit point. -/
theorem Itinerary.in_overlap (hi : i < n) {y : ℝ × ℝ} (hy : y ∈ S.realized i) :
    ∃ z ∈ (S.W i).overlap (S.W (i+1)), z ∈ ball (S.center i) (S.radius i) ∧ z.1 = y := by
  obtain ⟨p,hp,rfl⟩ := hy
  refine ⟨_,⟨A.act i p,⟨hp.1 _ hi.le,?_⟩,rfl⟩,hp.2 i hi,rfl⟩
  change A.act 1 (A.act i p) ∈ (S.W (i+1)).outerBox
  rw [A.add,add_comm (1:ℝ)]
  simpa only [Nat.cast_succ] using hp.1 (i+1) hi

/-- Mixed derivative bound on realized labels.
Compare the flight time with the local expression at the actual height. -/
theorem Itinerary.on_realized {δ C : ℝ} (hi : i < n) (hδ : 0 < δ) (hC : 0 ≤ C)
    (he : 0 ≤ η)
    (hb : ∀ z ∈ (S.W i).overlap (S.W (i+1)),
      MixedBound η C (travel A (S.W i).b (S.W (i+1)).b (1+z.2)) z.1 δ) :
    TimeEstimate η (max C (2*C/δ^η)) (S.a i) (S.realized i) := by
  apply time_modulus hδ hC he (isOpen_ball (x := (S.center i).1) (ε := S.radius i))
  · intro y hy
    obtain ⟨z,hz,hm,rfl⟩ := S.in_overlap hi hy
    have ht := mem_ball.mp hm
    rw [Prod.dist_eq] at ht
    exact (max_lt_iff.mp ht).1
  intro y hy
  obtain ⟨z,hz,hm,rfl⟩ := S.in_overlap hi hy
  exact ⟨_,hb z hz,((travel_height (S.W i).adapted (S.W (i+1)).adapted
    (S.overlap i hi) hm).symm).mono inter_subset_left⟩

end

/-- Uniform estimates for all itineraries.
Take common constants for all pairs of boxes in the atlas. -/
theorem all_times (s : Finset (Box A)) (hn : s.Nonempty)
    (hD : ∀ U ∈ s, ∀ p ∈ U.outerBox, DiskAt A η U.b p)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ H ≥ 0, ∀ n (S : Itinerary A n), (∀ j ≤ n, S.W j ∈ s) →
      ∀ i < n, TimeEstimate η H (S.a i) (S.realized i) := by
  classical
  choose d C hd hC h using fun U V : s =>
    U.val.uniform_time V.val (hD _ U.property) (hD _ V.property) hu hs he he'
  have ht : s.attach.Nonempty := by
    obtain ⟨u,hU⟩ := hn
    exact ⟨⟨u,hU⟩,Finset.mem_attach _ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (s.attach ×ˢ s.attach)
    (fun v => d v.1 v.2) (ht.product ht)
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image (s.attach ×ˢ s.attach)
    (fun v => C v.1 v.2) (ht.product ht)
  let δ := d a.1 a.2
  let K := C b.1 b.2
  refine ⟨max K (2*K/δ^η),(hC _ _).trans (le_max_left _ _),?_⟩
  intro n S hw i hi
  let U : s := ⟨S.W i,hw i hi.le⟩
  let V : s := ⟨S.W (i+1),hw (i+1) hi⟩
  have hm : (U,V) ∈ s.attach ×ˢ s.attach := by simp
  exact S.on_realized hi (hd a.1 a.2) (hC b.1 b.2) he.le
    (fun z hz => (h U V z hz).mono (hb _ hm) (ha _ hm))

end Flows.Anosov.Passage
