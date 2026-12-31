import Flows.Billiards3D.Rectangles.SmallPrepare
import Flows.Billiards3D.Rectangles.SmallWhole
import Flows.Billiards3D.Rectangles.SmallReduction

/-! # SmallUniform -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {β a K D e C lam : ℝ}

namespace Block
open Curvature
variable {b c B P Z L κ γ a₀ c₅ : ℝ} {W : Window.Data T} {ref : Orbit T}

/-- Choose the chart constant uniformly for
blocks with a fixed joining bound and incidence coefficient.
The Q5 and Q6 prefactors are chosen after the chart bound. -/
theorem uniform_q7_in (d : Control T) (hF : W.F = Window.frames ref)
    (hP : 1 ≤ P) (hD : 0 < D) (hb : 0 < b)
    (hq : ∀ w u : Orbit T, ‖dq w u 0‖ ≤ P * dist (w.point S 0) (u.point S 0))
    (hv : ∀ w u : Orbit T, ‖dv w u 0‖ ≤ dist (w.point S 0) (u.point S 0))
    (hs : SlopeEstimate T β b c B) (hc : 0 < c) (hB : 0 ≤ B)
    (ha : Alignment T lam β b L) (hC : 1 ≤ C) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ {A : Block S} {H : A.I × A.J → ℝ}
      {γ c₅ Z κ a₀ : ℝ}, 0 < γ → 0 < c₅ → 1 ≤ Z → κ ∈ Ioc (0:ℝ) 1 →
      κ < c*c₅/2 → κ < γ*c₅/2 → a₀ < γ/2 → a₀ < γ*c₅/2 →
      A.Q ⊆ W.source S → (∀ p, Slow (A.orbitAt p) β b) →
      (∀ p q : A.I × A.J, dist (A.point (q.1,p.2)) (A.point p) ≤
        D*dist (A.point p) (A.point q)) →
      A.Q1 H C → A.Q5 γ c₅ Z → A.Q6 H γ Z → ∃ hl : 3*(1+offset T) ≤ K,
        A.Q7In H κ a₀ (W.chart S hl) 2 := by
  have hT := W.horizon
  have ho := offset_pos hT
  have hr : 0 ≤ reach T D := by unfold reach; positivity
  let R := 2*P*reach T D
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨U,hu,hsize⟩ := Angles.common d hb
  obtain ⟨M₀,_,hg⟩ := geometry_bound hu hR L
  let K₀ := max (max 1 (C*C)) (max M₀ (3*(1+offset T)))
  have hk : 1 ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨K₀,hk,?_⟩
  intro K hK A H γ c₅ Z κ a₀ hγ h₅ hZ hκ hκ' hκ'' h₀ h₀' hU hw hj h₁ hq₅ hq₆
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp hK
  obtain ⟨hm,hl⟩ := max_le_iff.mp h₃
  refine ⟨hl,?_⟩
  apply from_geometry_in (U := W.chart S hl) hU (hk.trans hK) h₁ hq₅ hq₆ hC hZ
    (max_le_iff.mp h₂).2 h₅ hγ h₀ h₀' hκ'' (le_max_left (2*K) R)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),second_error h₅ hc hκ' B hB] with e he he' hsmall
  change 0 < e at he
  change e < 1 at he'
  intro p z hz ht
  let V := W.chart S hl
  let I := Prod.fst '' A.patch V p e
  let J := Prod.snd '' A.patch V p e
  have hd : A.Nearby z I J (R*e) := nearby he.le hr hP hq hv
    (fun x hx y hy => whole_distance hU hl he.le hz hD hj hx hy)
  have hi : ∀ x ∈ I, ∀ y ∈ J, Agree (A.orbitAt z) (A.orbitAt (x,y))
      (Icc (-(shorter c₅ e:ℤ)) (shorter c₅ e)) :=
    fun x hx y hy => ht ⟨_,A.point_regular (x,y)⟩ ((hd.section_dist x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le))
  have hz' : b ≤ (A.orbitAt z).cosine 0 := by simpa using hw z 0
  have hf := Window.Data.angles hF (SlopeData.contact hU z)
  exact hg K hm e he he'.le κ hκ d hl p z.1 z.2 _ hF hU
    ⟨z,hz,rfl⟩ ⟨z,hz,rfl⟩ hf (hsize _ hz') h₁ ha hb (by simp) hi
    (hd.slopes h₁ hw hs hB hsmall hi)

/-- Choose the chart constant uniformly for
blocks with a fixed joining bound and incidence coefficient.
The Q5 and Q6 prefactors are chosen after the chart bound. -/
theorem uniform_q7 (d : Control T) (hF : W.F = Window.frames ref)
    (hP : 1 ≤ P) (hD : 0 < D) (hb : 0 < b)
    (hq : ∀ w u : Orbit T, ‖dq w u 0‖ ≤ P * dist (w.point S 0) (u.point S 0))
    (hv : ∀ w u : Orbit T, ‖dv w u 0‖ ≤ dist (w.point S 0) (u.point S 0))
    (hs : SlopeEstimate T β b c B) (hc : 0 < c) (hB : 0 ≤ B)
    (ha : Alignment T lam β b L) (hC : 1 ≤ C) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ {A : Block S} {H : A.I × A.J → ℝ}
      {γ c₅ Z κ a₀ : ℝ}, 0 < γ → 0 < c₅ → 1 ≤ Z → κ ∈ Ioc (0:ℝ) 1 →
      κ < c*c₅/2 → κ < γ*c₅/2 → a₀ < γ/2 → a₀ < γ*c₅/2 →
      A.Q ⊆ W.source S → (∀ p, Slow (A.orbitAt p) β b) →
      (∀ p q : A.I × A.J, dist (A.point (q.1,p.2)) (A.point p) ≤
        D*dist (A.point p) (A.point q)) →
      A.Q1 H C → A.Q5 γ c₅ Z → A.Q6 H γ Z → A.Q7 H κ a₀ K 2 := by
  obtain ⟨K₀,hK,h⟩ := uniform_q7_in d hF hP hD hb hq hv hs hc hB ha hC
  refine ⟨K₀,hK,?_⟩
  intro K hk A H γ c₅ Z κ a₀ hγ h₅ hZ hκ hκ' hκ'' h₀ h₀' hU hw hj h₁ hq₅ hq₆
  obtain ⟨hl,h'⟩ := h K hk hγ h₅ hZ hκ hκ' hκ'' h₀ h₀' hU hw hj h₁ hq₅ hq₆
  exact h'.forget

end Block

end Flows.Billiards3D.Section
