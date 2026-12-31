module

public import Flows.Anosov.RelativeMotion.RelativeArcLength
public import Flows.Anosov.RelativeMotion.RelativeStableIntegral
public import Flows.Anosov.Visits.VisitsCompactOrigins
public import Flows.Anosov.Passages.TransverseGrowth

/-! # Contraction between the strong origins of a compact rectangle -/

@[expose] public section
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {L : ℝ}

/-- Bounded time shifts. -/
theorem bounded_times (A : Flow M) (T : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, |t| ≤ T → ∀ x y,
      dist (A.act t x) (A.act t y) ≤ L * dist x y := by
  obtain ⟨K,L,hK,hL,h⟩ := Transverse.growth A
  have hk := zero_lt_one.trans_le hK
  refine ⟨K * Real.exp (L*T),by positivity,?_⟩
  intro t ht x y
  have aux (s : ℝ) (hs : |s| = 1) (he : s * |t| = t) :
      dist (A.act t x) (A.act t y) ≤ K * Real.exp (L*T) * dist x y := by
    have hh := h s hs |t| (abs_nonneg _) x y
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hL.le)) hk.le) dist_nonneg)
  rcases le_total 0 t with hu|hu
  · exact aux 1 (by simp) (by rw [one_mul,abs_of_nonneg hu])
  exact aux (-1) (by simp) (by rw [neg_one_mul,abs_of_nonpos hu,neg_neg])

/-- Compact plaque domain.
The length argument applies to every compact rectangle in the open
disk and does not require returns at its four sides. -/
structure PlaqueDomain (U : Passage.Box A) where
  origins : Heights A U.b
  horizontal_inside : origins.I ⊆ ball (0:ℝ) U.r
  vertical_inside : origins.J ⊆ ball (0:ℝ) U.r
  first : IsCompact origins.I
  second : IsCompact origins.J

namespace PlaqueDomain
variable (Q : PlaqueDomain U)

/-- Pair of labels in the disk. -/
theorem pair_labels {x y : ℝ} (hx : x ∈ Q.origins.I) (hy : y ∈ Q.origins.J) :
    (x,y) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le (inner_labels U (Q.horizontal_inside hx)) (inner_labels U (Q.vertical_inside hy))

/-- Relative heights on strong unstable plaques. -/
theorem arc_phase {x v y : ℝ} (hx : x ∈ Q.origins.I) (hv : v ∈ Q.origins.I)
    (hy : y ∈ Q.origins.J) :
    arcTime U x y v = Q.origins.u v y - Q.origins.u x y := by
  have hh := Q.origins.regular.unstable (b := Q.origins.d) (h := Q.origins.h)
    Q.origins.ha hx hv hy
  simpa only [arcTime,advance,Flow.height,integral_x,zero_sub,Heights.u] using hh.symm

/-- All lifted arcs over a fixed compact rectangle.
Vary both endpoints and the stable label over the closed rectangle.
Their image is compact inside the given chart. -/
theorem arc_comparison :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Q.origins.I, ∀ y ∈ Q.origins.J,
      ∀ v ∈ Q.origins.I, Compares A U.b C (arc U x y v) := by
  let R := Q.origins
  let E := R.I ×ˢ R.J
  let K := E ×ˢ R.I
  have hc : IsCompact E := Q.first.prod Q.second
  have hk : IsCompact K := hc.prod Q.first
  have hu : ContinuousOn (Function.uncurry R.u) E := by
    have hh := ((continuous_shifts R hc).1.comp
      (continuousOn_id.prodMk (continuousOn_const (c := (0:ℝ))))
      (show MapsTo (fun z => (z,(0:ℝ))) E (E ×ˢ univ) from fun _ hx => ⟨hx,mem_univ _⟩)).snd
    simpa [Function.comp_def,shiftHeight] using hh
  let f := fun w : (ℝ × ℝ) × ℝ => ((w.2,w.1.2),arcTime U w.1.1 w.1.2 w.2)
  have ht : MapsTo f K U.b.target := by
    intro w hw
    exact (U.short _ (Q.pair_labels hw.1.1 hw.1.2) _ (Q.pair_labels hw.2 hw.1.2)).1.1.last
  have hf : ContinuousOn f K := by
    have h₁ : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => (w.2,w.1.2)) K := by fun_prop
    have h₂ := hu.comp h₁ (fun _ hw => ⟨hw.2,hw.1.2⟩)
    have h₃ := hu.comp (continuous_fst.continuousOn (s := K)) (fun _ hw => hw.1)
    exact h₁.prodMk ((h₂.sub h₃).congr fun _ hw => Q.arc_phase hw.1.1 hw.2 hw.1.2)
  have hh := U.b.symm.continuousOn.comp hf ht
  obtain ⟨C,hC,h⟩ := compact_scale U.adapted (hk.image_of_continuousOn hh) (by
    rintro _ ⟨w,hw,rfl⟩
    exact U.b.map_target (ht hw))
  exact ⟨C,hC,fun x hx y hy v hv => h _ (mem_image_of_mem _
    (show ((x,y),v) ∈ K from ⟨⟨hx,hy⟩,hv⟩))⟩

/-- Length proportional to label difference.
The horizontal lift starts on the disk at the first label. -/
theorem arc_lengths :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Q.origins.I, ∀ y ∈ Q.origins.J,
      ∀ v ∈ Q.origins.I, ∃ γ : ℝ → M, Tangent A.unstable γ ∧
        γ 0 = disk U.b (x,y) ∧ γ 1 = arc U x y v ∧
        Passage.length A γ ≤ ENNReal.ofReal (C * |v-x|) := by
  obtain ⟨C,hC,h⟩ := Q.arc_comparison
  refine ⟨C,hC,?_⟩
  intro x hx y hy v hv
  have ha : arcTime U x y x = 0 := by rw [Q.arc_phase hx hx hy,sub_self]
  have hh : A.Inside U.b (x,y) (v,y) (arcTime U x y x) := by
    rw [ha]
    exact (U.short _ (Q.pair_labels hx hy) _ (Q.pair_labels hv hy)).1.1
  have hb (w) (_ : w ∈ Q.origins.I) :
      A.un (↑(0:ℕ)) (arc U x y w) * (C * |v-x|) ≤ C * |v-x| := by
    rw [Nat.cast_zero,un,A.factor_zero,one_mul]
  obtain ⟨γ,hγ,he,hf,hl⟩ := final_length (Q.horizontal_inside hx) (Q.vertical_inside hy)
    Q.horizontal_inside (convex_iff_ordConnected.mpr Q.origins.first) hx hv hh (h x hx y hy) hb
  rw [Nat.cast_zero,A.zero,arc,ha] at he
  rw [Nat.cast_zero,A.zero] at hf
  exact ⟨γ,hγ,he,hf,hl⟩

end PlaqueDomain

namespace ReturnCell

/-- One common shift after contraction.
A strong lift from the first disk point arrives over the second
disk point with the difference of origin heights. -/
theorem shift_bound {t a b C K : ℝ} {p q : M} (ha : |a| ≤ L)
    (hc : 0 ≤ C) (h : ∀ s : ℝ, |s| ≤ L → ∀ p q, dist (A.act s p) (A.act s q) ≤ C * dist p q)
    (hk : dist (A.act t p) (A.act t (A.act (b-a) q)) ≤ K) :
    dist (A.act t (A.act a p)) (A.act t (A.act b q)) ≤ C * K := by
  have hh := (h a ha _ _).trans (mul_le_mul_of_nonneg_left hk hc)
  simp only [A.add] at hh ⊢
  rw [show a+(t+(b-a)) = t+b by ring, add_comm a t] at hh
  exact hh

end ReturnCell

namespace PlaqueDomain
variable (Q : PlaqueDomain U)

/-- Relative heights on strong stable plaques. -/
theorem vertical_phase {x y v : ℝ} (hx : x ∈ Q.origins.I) (hy : y ∈ Q.origins.J)
    (hv : v ∈ Q.origins.J) :
    A.advance U.b (x,y) (x,v) 0 = Q.origins.s x v - Q.origins.s x y := by
  have hh := Q.origins.regular.stable (a := Q.origins.a) (h := Q.origins.h)
    Q.origins.hd hx hy hv
  simpa only [advance,Flow.height,integral_y,zero_sub,Heights.s] using hh.symm

/-- Uniform bounds at both strong origins.
The estimate in negative time is linear in the unstable label distance,
including when the two labels coincide. -/
theorem contraction (hb : ∀ w ∈ Q.origins.I ×ˢ Q.origins.J,
    |Q.origins.s w.1 w.2| ≤ L ∧ |Q.origins.u w.1 w.2| ≤ L) :
    ∃ D C c : ℝ, 0 < D ∧ 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
    ∀ x ∈ Q.origins.I, ∀ y ∈ Q.origins.J,
      (∀ v ∈ Q.origins.J,
        dist (A.act t (Q.origins.oS x y)) (A.act t (Q.origins.oS x v)) ≤ D*exp (-c*t)) ∧
      (∀ v ∈ Q.origins.I,
        dist (A.act (-t) (Q.origins.oU x y)) (A.act (-t) (Q.origins.oU v y)) ≤ C*exp (-c*t)*|x-v|) := by
  obtain ⟨K,c,hK,hc,hk⟩ := Plante.rates A
  obtain ⟨D,hD,hd⟩ := bounded_times A L
  obtain ⟨C,hC,hl⟩ := Q.arc_lengths
  have hc' := zero_lt_one.trans_le hC
  refine ⟨D*K,D*K*C,c,by positivity,by positivity,hc,?_⟩
  intro t ht x hx y hy
  obtain ⟨hs,hu⟩ := hb (x,y) ⟨hx,hy⟩
  constructor
  · intro v hv
    have hh := (U.short _ (Q.pair_labels hx hy) _ (Q.pair_labels hx hv)).1
    have he := hh.stable U.adapted (hk t ht).1 rfl
    rw [U.adapted.2.2.2.1 _ _ hh.1.last,Q.vertical_phase hx hy hv] at he
    rw [mul_assoc]
    exact ReturnCell.shift_bound hs hD.le hd he
  · intro v hv
    obtain ⟨γ,hγ,h₀,h₁,h⟩ := hl x hx y hy v hv
    have he := hγ.distance (hk t ht).2 (mul_nonneg hc'.le (abs_nonneg _)) h
    have hh := (U.short _ (Q.pair_labels hx hy) _ (Q.pair_labels hv hy)).1
    rw [h₀,h₁,arc,arcTime,U.adapted.2.2.2.1 _ _ hh.1.last] at he
    have ha := Q.arc_phase hx hv hy
    unfold arcTime at ha
    rw [ha] at he
    refine (ReturnCell.shift_bound hu hD.le hd he).trans_eq ?_
    rw [abs_sub_comm x v]
    ring

end PlaqueDomain
end Flows.Anosov.Records
