module

public import Flows.Anosov.RelativeMotion.RelativeCentered
public import Flows.Anosov.RelativeMotion.RelativeJoint

/-! # Extending the chosen disks -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {p q : M} {δ : ℝ} {T S : Chain A} {m : ℕ}

/-- Extension to nearby points.
Retain arbitrarily many initial disks by continuity over a finite time interval. -/
theorem Parameters.extend (P : Parameters A) :
    ∃ δ > 0, ∀ U ∈ P.s, ∀ p ∈ U.core, ∃ T : Chain A, T.W 0 = U ∧
      T.Centered P p δ ∧ ∀ m : ℕ, ∀ᶠ q in 𝓝 p, ∃ S : Chain A,
        T.Agree S m ∧ S.Centered P q δ := by
  classical
  obtain ⟨d,hd,h⟩ := P.centered
  choose B hB hB' using P.cover
  refine ⟨d/2,half_pos hd,?_⟩
  intro U hu p hp
  let W : ℕ → Box A := fun i => if i = 0 then U else B (A.act i p)
  have hw (i : ℕ) : W i ∈ P.s ∧ A.act i p ∈ (W i).core := by
    by_cases hi : i = 0
    · simpa only [hi,W,ite_true,Nat.cast_zero,A.zero] using And.intro hu hp
    simpa only [W,hi,ite_false] using And.intro (hB (A.act i p)) (hB' (A.act i p))
  obtain ⟨T,he,ht⟩ := h p W (fun i => (hw i).1) (fun i => (hw i).2)
  refine ⟨T,by rw [he]; simp [W],⟨ht.boxes,ht.core,
    fun i q hq => ht.margin i q (ball_subset_ball (half_lt_self hd).le hq)⟩,?_⟩
  intro m
  have hn : ∀ᶠ q in 𝓝 p, ∀ i ∈ Iic m, A.act i q ∈ (T.W i).core ∧
      dist (A.act i q) (A.act i p) < d/2 := by
    refine (eventually_all_finite (finite_Iic m)).mpr ?_
    intro i _
    exact ((A.spatial i).continuous.continuousAt.eventually
      ((T.W i).toWindow.open_core.mem_nhds (ht.core i))).and
      ((A.spatial i).continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos hd)))
  filter_upwards [hn] with q hq
  let V := fun i : ℕ => if i ≤ m then T.W i else B (A.act i q)
  have hv (i : ℕ) : V i ∈ P.s ∧ A.act i q ∈ (V i).core := by
    by_cases hi : i ≤ m
    · simpa only [V,ite_eq_left hi] using And.intro (ht.boxes i) (hq i hi).1
    simpa only [V,ite_eq_right hi] using And.intro (hB (A.act i q)) (hB' (A.act i q))
  obtain ⟨S,he',hs⟩ := h q V (fun i => (hv i).1) (fun i => (hv i).2)
  exact ht.keep hd hs (fun i hi => by rw [he']; exact (ite_eq_left hi).symm)
    (fun i hi => (hq i hi).2)

/-- Coordinate agreement.
The initial charts determine both coordinate maps. -/
theorem Chain.Agree.coord_eq (h : T.Agree S m) {i : ℕ} (hi : i ≤ m) :
    coord (T.cut 0).f i = coord (S.cut 0).f i ∧ coord (T.cut 0).g i = coord (S.cut 0).g i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨hf,hg⟩ := ih (Nat.le_of_succ_le hi)
    simp only [coord,hf,hg]
    simp only [Itinerary.f,Itinerary.g,cut,h.boxes i (Nat.le_of_succ_le hi),
      h.boxes (i+1) hi,h.centers i hi,and_self]

/-- Equality of flight terms.
Keep the two signed derivatives in the common block. -/
theorem Chain.Agree.term_eq (h : T.Agree S m) {i : ℕ} (hi : i < m) :
    term (T.cut 0) i = term (S.cut 0) i := by
  obtain ⟨hf,hg⟩ := h.coord_eq hi.le
  have ha : (T.cut 0).a i = (S.cut 0).a i := by
    simp only [Itinerary.a,cut,h.boxes i hi.le,h.boxes (i+1) hi,h.centers i hi]
  funext x z
  rw [term,term,mixed,mixed,hf,hg,ha]

/-- Equality of block sums.
Allow an arbitrary weight. -/
theorem Chain.Agree.block_eq (h : T.Agree S m) (w : ℝ → ℝ) (y : ℝ) :
    T.block w y m = S.block w y m := by
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  rw [Chain.adjusted,Chain.adjusted,h.term_eq (Finset.mem_range.mp hi)]

end Flows.Anosov.Relative
