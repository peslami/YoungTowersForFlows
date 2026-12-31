module

public import Flows.Anosov.Scales.ScalesReverseSlice

/-! # Inverting the passage maps -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {η α β γ ζ : ℝ} {F : Slice (exchange (Q.S.W n)) n P'.r}
    {S : Itinerary A.backward n}

/-- Two inverse relations.
Recover the initial labels in the reversed passage. -/
theorem Margins.inverse (h : Margins Q η) (ht : F.Tracks P'.s S)
    (hv : S.W n = exchange Q.U)
    (hi : F.I = coord Q.S.g n '' Icc Q.c Q.d)
    (hj : F.J = coord Q.S.f n '' Icc Q.a Q.b)
    (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    coord S.f n (coord Q.S.g n y) = y ∧ coord S.g n (coord Q.S.f n x) = x := by
  obtain ⟨hw,_,_,_,hf⟩ := ht
  obtain ⟨hp,he⟩ := (hf _ (hi.ge (mem_image_of_mem _ hy)) _
    (hj.ge (mem_image_of_mem _ hx))).2.2
  have hr := S.read hp le_rfl
  rw [hv,hw,he] at hr
  have hh := hr.symm.trans (h.returned hx hy).2
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

/-- Pairing criterion.
Use the endpoint identities to identify the reversed band. -/
theorem Margins.paired_at (h : Margins Q η) (ht : F.Tracks P'.s S)
    (hv : S.W n = exchange Q.U)
    (hi : F.I = coord Q.S.g n '' Icc Q.c Q.d)
    (hj : F.J = coord Q.S.f n '' Icc Q.a Q.b)
    (ha : α < β) (hb : coord Q.S.g n '' Icc Q.c Q.d = Icc α β)
    (hc : γ < ζ) (hd : coord Q.S.f n '' Icc Q.a Q.b = Icc γ ζ)
    (hl : l' ≤ Q.d-Q.c) :
    ∃ R : Band P' n l', Paired Q R := by
  have hf := fun y hy => (h.inverse ht hv hi hj (left_mem_Icc.mpr Q.hor.le) (y := y) hy).1
  have hg := fun x hx => (h.inverse ht hv hi hj (x := x) hx (left_mem_Icc.mpr Q.ver.le)).2
  have h₁ := hf _ (left_mem_Icc.mpr Q.ver.le)
  have h₂ := hf _ (right_mem_Icc.mpr Q.ver.le)
  have hh : |coord S.f n β - coord S.f n α| = Q.d-Q.c := by
    rcases Q.image_ends ha hb with ⟨he,hf⟩|⟨he,hf⟩
    · rw [← he,← hf,h₁,h₂,abs_of_pos (sub_pos.mpr Q.ver)]
    rw [← he,← hf,h₁,h₂,abs_sub_comm,abs_of_pos (sub_pos.mpr Q.ver)]
  refine ⟨⟨_,F,S,ht,α,β,γ,ζ,ha,hc,hi.trans hb,(hj.trans hd).ge,
    hb.ge.trans h.vertical,hd.ge.trans h.horizontal,hl.trans_eq hh.symm⟩,
    reverse_disk _,?_,hb,?_,fun _ hy => hf _ hy⟩
  · change coord S.g n '' Icc γ ζ = Icc Q.a Q.b
    rw [← hd, image_image]
    exact image_congr hg |>.trans (image_id _)
  intro u hu
  obtain ⟨x,hx,rfl⟩ := hd.ge hu
  exact congrArg (coord Q.S.f n) (hg _ hx)

end Flows.Anosov.Scales
