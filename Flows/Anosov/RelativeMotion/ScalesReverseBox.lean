module

public import Flows.Anosov.RelativeMotion.ScalesReverseDisk

/-! # Exchange of the coordinates in a flow box -/

@[expose] public section
open Set Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Flow.Normal Passage Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η : ℝ}
variable {u v z : ℝ × ℝ}

/-- Two origins.
Reverse both lifted coordinate routes. -/
theorem both_reverse (hb : A.Adapted b) (h : Heights.Both A b z.swap) :
    Heights.Both A.backward (reverseBox b) z := by
  have h₀ (u : ℝ × ℝ) (hu : A.Inside b 0 u.swap 0) :
      A.backward.Inside (reverseBox b) 0 u 0 ∧
      A.backward.advance (reverseBox b) 0 u 0 = -A.advance b 0 u.swap 0 := by
    have hh := inside_reverse hb (u := 0) (v := u) hu
    have he := height_reverse hb (u := 0) (v := u) hu (right_mem_Icc.mpr zero_le_one)
    rw [neg_zero] at hh he
    exact ⟨hh,he⟩
  obtain ⟨ha,hb',hc,hd⟩ := h
  obtain ⟨ha',he⟩ := h₀ (0,z.2) hc
  obtain ⟨hc',hf⟩ := h₀ (z.1,0) ha
  refine ⟨ha',?_,hc',?_⟩
  · rw [he]
    exact inside_reverse hb hd
  rw [hf]
  exact inside_reverse hb hb'

/-- Distance preservation.
Exchange the factors and reverse the time coordinate. -/
theorem reverse_dist (w : Coordinates) : dist (reverseLabels w) 0 = dist w 0 := by
  change dist (w.1.swap,-w.2) 0 = _
  simp only [Prod.dist_eq, Prod.fst_zero,Prod.snd_zero,Prod.fst_swap,Prod.snd_swap]
  rw [max_comm (dist w.1.2 0),dist_zero_right (-w.2),norm_neg,dist_zero_right w.2]

/-- Exchanged box.
Preserve the radii and exchange the plaque directions. -/
def exchange (U : Box A) : Box A.backward := by
  have hs (u : ℝ × ℝ) (hu : u ∈ closedBall 0 (2*U.r)) :
      u.swap ∈ closedBall 0 (2*U.r) := by
    simp only [mem_closedBall,Prod.dist_eq,Prod.fst_swap,Prod.snd_swap,
      Prod.fst_zero,Prod.snd_zero] at hu ⊢
    rwa [max_comm]
  refine ⟨⟨reverseBox U.b,reverse_adapted U.adapted,U.r,U.pos,?_,?_⟩,U.size,?_⟩
  · intro w hw
    refine ⟨mem_univ _,U.outer ?_⟩
    change dist (reverseLabels w) 0 ≤ _
    rwa [reverse_dist]
  · exact fun u hu => both_reverse U.adapted (U.sides _ (hs u hu))
  intro u hu v hv
  obtain ⟨hl,ha⟩ := U.short _ (hs u hu) _ (hs v hv)
  have hh := short_reverse U.adapted (u := u) (v := v) hl
  have he := height_reverse U.adapted (u := u) (v := v) hl.toInside
    (right_mem_Icc.mpr zero_le_one)
  rw [neg_zero] at hh he
  refine ⟨hh,?_⟩
  unfold advance
  rw [he,abs_neg]
  exact ha

/-- Domains.
Identify the original and reversed core and outer box. -/
theorem exchange_regions (U : Box A) :
    (exchange U).core = U.core ∧ (exchange U).outerBox = U.outerBox := by
  have h (p : M) : p ∈ (exchange U).b.source ↔ p ∈ U.b.source :=
    ⟨fun hp => hp.1,fun hp => ⟨hp,mem_univ _⟩⟩
  constructor
  · ext p
    exact and_congr (h p) (show dist (reverseLabels (U.b p)) 0 < U.r ↔ dist (U.b p) 0 < U.r
      by rw [reverse_dist])
  ext p
  exact and_congr (h p) (show dist (reverseLabels (U.b p)) 0 ≤ 2*U.r ↔ dist (U.b p) 0 ≤ 2*U.r
    by rw [reverse_dist])

/-- Regularity in the outer box.
Apply the reversed chart estimate at each point. -/
theorem exchange_regular (U : Box A)
    (hd : ∀ p ∈ U.outerBox, DiskAt A η U.b p) (he : 0 ≤ η) (he' : η ≤ 1) :
    ∀ p ∈ (exchange U).outerBox, DiskAt A.backward η (exchange U).b p := by
  rw [(exchange_regions U).2]
  exact fun p hp => disk_reverse (hd p hp) he he'

end Flows.Anosov.Scales
