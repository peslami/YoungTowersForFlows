module

public import Flows.Anosov.RelativeMotion.RelativeChain

/-! # Prescribed end disks -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Choice of end disks.
Track the reference orbit and nearby segments. -/
theorem end_charts (P : Parameters A) :
    ∃ δ > 0, ∀ U ∈ P.s, ∀ V ∈ P.s, ∀ p ∈ U.core, ∀ n : ℕ, A.act n p ∈ V.core →
      (n = 0 → V = U) → ∃ S : Itinerary A n,
        S.W 0 = U ∧ S.W n = V ∧ (∀ i ≤ n, S.W i ∈ P.s) ∧
        ∀ q : M, (∀ i ≤ n, dist (A.act i q) (A.act i p) < δ) → S.follows q := by
  classical
  choose d hd h using Box.overlap_radius (A := A)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (P.s ×ˢ P.s)
    (fun v => d v.1 v.2) (P.nonempty.product P.nonempty)
  refine ⟨d a.1 a.2,hd _ _,?_⟩
  intro U hu V hv p hp n hn he
  choose B hB hB' using P.cover
  let W : ℕ → Box A := fun i => if i = 0 then U else if i = n then V else B (A.act i p)
  have h₀ : W 0 = U := by simp [W]
  have h₁ : W n = V := by
    by_cases hz : n = 0
    · rw [hz,h₀,he hz]
    simp [W,hz]
  have hw (i : ℕ) : W i ∈ P.s ∧ A.act i p ∈ (W i).core := by
    by_cases hi : i = 0
    · rwa [hi,h₀,Nat.cast_zero,A.zero,and_iff_right hu]
    by_cases hj : i = n
    · rwa [hj,h₁,and_iff_right hv]
    simpa only [W,hi,hj,ite_false] using And.intro (hB (A.act i p)) (hB' (A.act i p))
  have hq (i : ℕ) : A.act 1 (A.act i p) ∈ (W (i+1)).core := by
    rw [A.add,add_comm (1:ℝ)]
    simpa only [Nat.cast_succ] using (hw (i+1)).2
  choose z r ho hb using fun i => h (W i) (W (i+1)) _ (hw i).2 (hq i)
  refine ⟨⟨W,z,r,fun i _ => ho i⟩,h₀,h₁,fun i _ => (hw i).1,?_⟩
  intro q hq'
  have hs (i) (hi : i ≤ n) :=
    hb i (A.act i q) (mem_ball.mpr ((hq' i hi).trans_le
      (ha (W i,W (i+1)) (Finset.mem_product.mpr ⟨(hw i).1,(hw (i+1)).1⟩))))
  exact ⟨fun i hi => (hs i hi).1,fun i hi => (hs i hi.le).2⟩

/-- Tracking with a specified arrival disk.
Shrink the radius of the initial rectangle uniformly. -/
theorem end_tracks (P : Parameters A) :
    ∃ r > 0, ∃ hr : r ≤ P.r, ∀ U ∈ P.s, ∀ V ∈ P.s,
      ∀ n (R : Slice U n r), (U.b (R.point R.x₀ R.y₀)).2 = 0 →
      A.act n (R.point R.x₀ R.y₀) ∈ V.core → (n = 0 → V = U) →
      ∃ S : Itinerary A n, (widen R hr).Tracks P.s S ∧ S.W n = V ∧
        ∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y) := by
  obtain ⟨δ,hδ,h⟩ := end_charts P
  obtain ⟨a,ha,hc⟩ := close_slices P.s P.nonempty P.cover hδ
  refine ⟨min a P.r,lt_min ha P.radius,min_le_right _ _,?_⟩
  intro U hu V hv n R hz hn he
  obtain ⟨S,hS,hV,hw,hf⟩ := h U hu V hv _ R.reference n hn he
  have ht : Close R δ := hc U hu n (widen R (min_le_left _ _)) hz
  have hh : ∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y) :=
    fun x hx y hy => hf _ (fun i hi => (ht x hx y hy i hi).1)
  refine ⟨S,⟨hS,hw,0,by simp,?_⟩,hV,hh⟩
  intro x hx y hy
  rw [A.zero]
  exact ⟨hh x hx y hy,R.labels x hx y hy,
    hf _ (fun i hi => (ht x hx y hy i hi).2.1),(ht x hx y hy 0 (Nat.zero_le _)).2.2⟩

end Flows.Anosov.Scales
