module

public import Flows.Anosov.Scales.ScalesReverseWidth
public import Flows.Anosov.RelativeMotion.ScalesEndCharts

/-! # Constructing a reversed slice -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {η α β : ℝ}

/-- Terminal stable length.
Use the bounded stable factor at positive times. -/
theorem terminal_stable (P : Parameters A) :
    ∃ B > 0, ∀ l n (Q : Band P n l), ∀ α β : ℝ, α < β →
      coord Q.S.g n '' Icc Q.c Q.d = Icc α β → β-α ≤ B*(Q.d-Q.c) := by
  obtain ⟨K,hK,h⟩ := stable_widths P
  obtain ⟨C,hC,hc⟩ := stable_bounded A 0
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro l n Q α β ha hb
  have he : β-α = |coord Q.S.g n Q.d - coord Q.S.g n Q.c| := by
    rcases Q.image_ends ha hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂,abs_of_pos (sub_pos.mpr ha)]
    rw [h₁,h₂,abs_sub_comm,abs_of_pos (sub_pos.mpr ha)]
  rw [he,mul_assoc]
  have hh := (h l n Q _ (left_mem_Icc.mpr Q.hor.le) _ (left_mem_Icc.mpr Q.ver.le)).1
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hc n (by simp) _) (sub_nonneg.mpr Q.ver.le)) hK.le)

/-- Reversing a slice.
Start at the exchanged terminal disk with the two image intervals. -/
theorem reverse_slice (P : Parameters A) (P' : Parameters A.backward)
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ l n (Q : Band P n l), Margins Q η →
      ∀ α β : ℝ, α < β → coord Q.S.g n '' Icc Q.c Q.d = Icc α β →
      ∃ F : Slice (exchange (Q.S.W n)) n r,
        F.I = coord Q.S.g n '' Icc Q.c Q.d ∧ F.J = coord Q.S.f n '' Icc Q.a Q.b ∧
        F.point F.x₀ F.y₀ = Q.terminal Q.a Q.c := by
  obtain ⟨C,hC,hc⟩ := arc_scale P'.s P'.nonempty
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨D,hD,hd⟩ := reverse_width P
  obtain ⟨B,hB,hb⟩ := terminal_stable P
  obtain ⟨δ,hδ,h⟩ := short_rectangles P'.s P'.nonempty hr
  let η := min δ (min (δ/B) (r/C/D))
  have hη : 0 < η := lt_min hδ (lt_min (by positivity) (by positivity))
  refine ⟨η,hη,?_⟩
  intro l n Q hm α β ha he
  let V := exchange (Q.S.W n)
  let f := coord Q.S.f n
  let g := coord Q.S.g n
  have hu : V ∈ P'.s := hs _ (Q.track.2.1 n le_rfl)
  have hx := left_mem_Icc.mpr Q.hor.le
  have hy := left_mem_Icc.mpr Q.ver.le
  have hg : g Q.c ∈ Icc α β := he.le (mem_image_of_mem _ hy)
  have hf : f Q.a ∈ f '' Icc Q.a Q.b := mem_image_of_mem _ hx
  have hw := hm.short _ (right_mem_Icc.mpr Q.ver.le) _ hy
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr Q.ver)] at hw
  have h₁ : η ≤ δ/B := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : η ≤ r/C/D := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ : η ≤ δ := min_le_left _ _
  have hw' : β-α < δ := (hb l n Q _ _ ha he).trans_lt
    ((by rw [mul_comm]; exact (lt_div_iff₀ hB).mp (hw.trans_le h₁)) : B*(Q.d-Q.c) < δ)
  have hi : Icc α β ⊆ ball (g Q.c) δ := by
    intro z hz
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2,hg.1,hg.2]
  have hj : f '' Icc Q.a Q.b ⊆ ball (f Q.a) δ := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hm.narrow _ hz _ hx).trans_le h₃
  have hh := h V hu _ _ _ _ _ hg hf (he.ge.trans hm.vertical) hm.horizontal hi hj
  have hb' (p) (hp : p ∈ arc V (g Q.c) (f Q.a) '' Icc α β) :
      (β-α)*A.backward.un n p ≤ r/C := by
    rw [← he] at hp
    have hi := hd l n Q η hm _ hx p hp
    rcases Q.image_ends ha he with ⟨h₁,h₂'⟩|⟨h₁,h₂'⟩
    · rw [h₁,h₂',abs_of_pos (sub_pos.mpr ha)] at hi
      exact hi.trans (by rw [mul_comm]; exact (le_div_iff₀ hD).mp (hw.le.trans h₂))
    rw [h₁,h₂',abs_sub_comm,abs_of_pos (sub_pos.mpr ha)] at hi
    exact hi.trans (by rw [mul_comm]; exact (le_div_iff₀ hD).mp (hw.le.trans h₂))
  obtain ⟨F,hI,hJ,_,hp⟩ := hh.slice (n := n) hC' (hc _ hu) hb'
  exact ⟨F,hI.trans he.symm,hJ,hp⟩

end Flows.Anosov.Scales
