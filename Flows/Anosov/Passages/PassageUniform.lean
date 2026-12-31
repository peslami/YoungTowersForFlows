module

public import Flows.Anosov.Passages.PassageCover

/-! # One itinerary for all nearby orbit segments -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M}

/-- Common domain radius.
Take a uniform lower bound over the finite family of pairs of boxes. -/
theorem common (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ δ > 0, ∀ U ∈ s, ∀ p ∈ U.core, ∀ n : ℕ, ∃ S : Itinerary A n,
      S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      ∀ q : M, (∀ i ≤ n, dist (A.act i q) (A.act i p) < δ) → S.follows q := by
  classical
  choose d hd h using Box.overlap_radius (A := A)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (s ×ˢ s)
    (fun v => d v.1 v.2) (hn.product hn)
  refine ⟨d a.1 a.2,hd _ _,?_⟩
  intro U hu p hp n
  choose B hB hB' using hc
  let W : ℕ → Box A := fun i => if i = 0 then U else B (A.act i p)
  have hw (i : ℕ) : W i ∈ s ∧ A.act i p ∈ (W i).core := by
    by_cases hi : i = 0
    · simpa only [hi,W,ite_true,Nat.cast_zero,A.zero] using And.intro hu hp
    simpa only [W,hi,ite_false] using And.intro (hB (A.act i p)) (hB' (A.act i p))
  have hq (i : ℕ) : A.act 1 (A.act i p) ∈ (W (i+1)).core := by
    rw [A.add,add_comm (1:ℝ)]
    simpa only [Nat.cast_succ] using (hw (i+1)).2
  choose z r ho hb using fun i => h (W i) (W (i+1)) _ (hw i).2 (hq i)
  refine ⟨⟨W,z,r,fun i _ => ho i⟩,by simp [W],fun i _ => (hw i).1,?_⟩
  intro q hq'
  have hs (i) (hi : i ≤ n) :=
    hb i (A.act i q) (mem_ball.mpr ((hq' i hi).trans_le
      (ha (W i,W (i+1)) (Finset.mem_product.mpr ⟨(hw i).1,(hw (i+1)).1⟩))))
  exact ⟨fun i hi => (hs i hi).1,fun i hi => (hs i hi.le).2⟩

end Flows.Anosov.Passage
