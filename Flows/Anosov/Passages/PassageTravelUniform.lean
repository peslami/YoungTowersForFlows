module

public import Flows.Anosov.Passages.PassageTravelCover

/-! # Itineraries with control on every step -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {η : ℝ}

/-- Uniform time bounds along an itinerary.
Use the ball of each step for the mixed derivative estimate. -/
def Itinerary.timeBound {n : ℕ} (S : Itinerary A n) (η C : ℝ) :=
  ∀ i < n, MixedBound η C (S.a i) (S.center i).1 (S.radius i)

/-- Choice of common constants.
Combine the bounds for the finitely many ordered pairs of boxes. -/
theorem common_time (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core)
    (hD : ∀ U ∈ s, ∀ p ∈ U.outerBox, DiskAt A η U.b p)
    (hu : RegularLine A A.unstable A.stable η) (hs : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ U ∈ s, ∀ p ∈ U.core, ∀ n : ℕ, ∃ S : Itinerary A n,
      S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ S.timeBound η C ∧
      ∀ q : M, (∀ i ≤ n, dist (A.act i q) (A.act i p) < δ) → S.follows q := by
  classical
  choose d C hd hC h using fun U V : s =>
    U.val.time_cover V.val (hD _ U.property) (hD _ V.property) hu hs he he'
  have ht : s.attach.Nonempty := by
    obtain ⟨u,hu⟩ := hn
    exact ⟨⟨u,hu⟩,Finset.mem_attach _ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (s.attach ×ˢ s.attach)
    (fun v => d v.1 v.2) (ht.product ht)
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image (s.attach ×ˢ s.attach)
    (fun v => C v.1 v.2) (ht.product ht)
  refine ⟨C b.1 b.2,hC _ _,d a.1 a.2,hd _ _,?_⟩
  intro U hU p hp n
  choose B hB hB' using hc
  let W : ℕ → s := fun i => if i = 0 then ⟨U,hU⟩ else ⟨B (A.act i p),hB _⟩
  have hw (i : ℕ) : A.act i p ∈ (W i).val.core := by
    by_cases hi : i = 0
    · simpa only [hi,W,ite_true,Nat.cast_zero,A.zero] using hp
    simpa only [W,hi,ite_false] using hB' (A.act i p)
  have hq (i : ℕ) : A.act 1 (A.act i p) ∈ (W (i+1)).val.core := by
    rw [A.add,add_comm (1:ℝ)]
    simpa only [Nat.cast_succ] using hw (i+1)
  have ht' (i : ℕ) : (W i,W (i+1)) ∈ s.attach ×ˢ s.attach := by simp
  choose z r ho hk hf using fun i => h (W i) (W (i+1)) _ (hw i) (hq i)
  refine ⟨⟨fun i => (W i).val,z,r,fun i _ => ho i⟩,by simp [W],fun i _ => (W i).property,
    fun i _ => (hk i).mono (hb _ (ht' i)) le_rfl,?_⟩
  intro q hq'
  have hh (i) (hi : i ≤ n) :=
    hf i (A.act i q) (mem_ball.mpr ((hq' i hi).trans_le (ha _ (ht' i))))
  exact ⟨fun i hi => (hh i hi).1,fun i hi => (hh i hi.le).2⟩

end Flows.Anosov.Passage
