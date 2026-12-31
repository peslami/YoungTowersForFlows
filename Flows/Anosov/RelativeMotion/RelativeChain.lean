module

public import Flows.Anosov.RelativeMotion.RelativeArcScale

/-! # Consistent itineraries at all depths -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {r t : ℝ} {n : ℕ}

/-- Chain of boxes.
Specify the charts and overlaps along the full forward orbit. -/
structure Chain (A : Flow M) where
  W : ℕ → Box A
  center : ℕ → Coordinates
  radius : ℕ → ℝ
  overlap : ∀ i, ball (center i) (radius i) ⊆ domain A (W i).b (W (i+1)).b 1

/-- Finite prefix.
Restrict the same chain to any prescribed depth. -/
def Chain.cut (T : Chain A) (n : ℕ) : Itinerary A n :=
  ⟨T.W,T.center,T.radius,fun i _ => T.overlap i⟩

/-- Consistency of mixed terms.
Keep each term fixed under extension of the passage. -/
theorem Chain.prefix (T : Chain A) (m n i : ℕ) : term (T.cut m) i = term (T.cut n) i := rfl

/-- Common chain.
Use one choice of boxes for every finite depth at the reference point. -/
theorem common_chain (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ δ > 0, ∀ U ∈ s, ∀ p ∈ U.core, ∃ T : Chain A,
      T.W 0 = U ∧ (∀ i, T.W i ∈ s) ∧ ∀ n : ℕ, ∀ q : M,
      (∀ i ≤ n, dist (A.act i q) (A.act i p) < δ) → (T.cut n).follows q := by
  classical
  choose d hd h using Box.overlap_radius (A := A)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (s ×ˢ s)
    (fun v => d v.1 v.2) (hn.product hn)
  refine ⟨d a.1 a.2,hd _ _,?_⟩
  intro U hu p hp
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
  refine ⟨⟨W,z,r,ho⟩,by simp [W],fun i => (hw i).1,?_⟩
  intro n q hq'
  have hs (i) (hi : i ≤ n) :=
    hb i (A.act i q) (mem_ball.mpr ((hq' i hi).trans_le
      (ha (W i,W (i+1)) (Finset.mem_product.mpr ⟨(hw i).1,(hw (i+1)).1⟩))))
  exact ⟨fun i hi => (hs i hi).1,fun i hi => (hs i hi.le).2⟩

/-- Larger slice radius.
Retain the labels and points of a shorter slice. -/
def widen (R : Slice U n r) (h : r ≤ t) : Slice U n t :=
  { R with
    unstable := by
      intro x hx u hu
      obtain ⟨γ,hγ,h₀,h₁,hℓ⟩ := R.unstable _ hx _ hu
      exact ⟨γ,hγ,h₀,h₁,hℓ.trans (ENNReal.ofReal_le_ofReal h)⟩
    stable := by
      intro x hx y hy v hv
      obtain ⟨γ,hγ,h₀,h₁,hℓ⟩ := R.stable _ hx _ hy _ hv
      exact ⟨γ,hγ,h₀,h₁,hℓ.trans (ENNReal.ofReal_le_ofReal h)⟩ }

/-- Tracking lifts.
Track the lifted rectangle and the horizontal coordinates simultaneously. -/
theorem Parameters.track_lifts (P : Parameters A) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s, ∀ p ∈ U.core,
      (U.b p).2 = 0 → ∃ T : Chain A, ∀ n (R : Slice U n r),
        R.point R.x₀ R.y₀ = p → (widen R hr).Tracks P.s (T.cut n) ∧
        ∀ x ∈ R.I, ∀ y ∈ R.J, (T.cut n).follows (R.point x y) := by
  obtain ⟨δ,hδ,h⟩ := common_chain P.s P.nonempty P.cover
  obtain ⟨a,ha,hc⟩ := close_slices P.s P.nonempty P.cover hδ
  refine ⟨min a P.r,lt_min ha P.radius,min_le_right _ _,?_⟩
  intro U hu p hp hz
  obtain ⟨T,hT,hw,hf⟩ := h U hu p hp
  refine ⟨T,?_⟩
  intro n R he
  subst p
  have ht : Close R δ := hc U hu n (widen R (min_le_left _ _)) hz
  have hh : ∀ x ∈ R.I, ∀ y ∈ R.J, (T.cut n).follows (R.point x y) :=
    fun x hx y hy => hf n _ (fun i hi => (ht x hx y hy i hi).1)
  refine ⟨⟨hT,fun i _ => hw i,0,by simp,?_⟩,hh⟩
  intro x hx y hy
  rw [A.zero]
  exact ⟨hh x hx y hy,R.labels x hx y hy,
    hf n _ (fun i hi => (ht x hx y hy i hi).2.1),(ht x hx y hy 0 (Nat.zero_le _)).2.2⟩

/-- Consistent tracking.
Choose the chain before fixing the stopping time. -/
theorem Parameters.chains (P : Parameters A) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s, ∀ p ∈ U.core,
      (U.b p).2 = 0 → ∃ T : Chain A, ∀ n (R : Slice U n r),
        R.point R.x₀ R.y₀ = p → (widen R hr).Tracks P.s (T.cut n) := by
  obtain ⟨r,h,hr,ht⟩ := P.track_lifts
  refine ⟨r,h,hr,?_⟩
  intro U hu p hp hz
  obtain ⟨T,hT⟩ := ht U hu p hp hz
  exact ⟨T,fun n R he => (hT n R he).1⟩

end Flows.Anosov.Relative
