import Flows.Billiards3D.Connectivity.ExceptionalCone
/-! # The entire family of rays through double contacts has zero volume -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

abbrev vol6 : Measure (X) := (volume : Measure E3).prod (volume : Measure E3)

theorem source_ae (b : Label T) : ∀ᵐ v ∂vol6,
    v.1 ≠ 0 → frame v ≠ 0 → NoMore T (source b v) := by
  have hm : Measurable (source b) := by
    unfold source tangent frame direct
    simp only [perpOp_apply]
    fun_prop
  have h (w : List (Label T)) (c : Label T) :=
    regular_null vol6
      ((tanH (T.ctr c.1 c.2) (T.radius c.1) ∘ route (w.map wall)) ∘ source b)
      ((measurable_tanH.comp (measurable_route _)).comp hm)
  filter_upwards [ae_all_iff.mpr fun w => ae_all_iff.mpr fun c => h w c] with v hv
  intro hp hf w c l hl hw ht hg
  exact tangent_rank (x:=v) hp hf hw hl ht (T.radius_pos _) hg (hv w c hg)

def badSource (b : Label T) (l : List (Label T)) : Set (X) :=
  {v | v.1 ≠ 0 ∧ frame v ≠ 0 ∧ ¬ NoMore T (source b v) ∧
    DifferentiableAt ℝ (route (l.map wall)) (source b v)}

theorem image_null (m : Fin T.k) (b : Label T) (l : List (Label T)) (w : X) :
    vol6 (sweep m b l w '' badSource b l) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
  · rintro v ⟨h,h',_,hd⟩
    exact (sweep_diff h h' hd w).differentiableWithinAt
  suffices h : ∀ᵐ v ∂vol6, v ∉ badSource b l from by
    have hz := ae_iff.mp h
    simp only [not_not] at hz
    exact hz
  filter_upwards [source_ae b] with v hv
  exact fun h => h.2.2.1 (hv h.1 h.2.1)

def Witness (T : Table) (m : Fin T.k) :=
  ∀ u ∈ Ω, ∃ (a : ℕ → Orbit T) (x : Positions) (z : Word T),
    Converges a x z ∧ state x 0 = out T m u

theorem avoid_rays (hex : Witness T m) (w : X) :
    ∀ᵐ v ∂vol6, ∀ u ∈ Ω, ∀ s : ℝ, ray w s u = v → u ∈ good T m := by
  have hh (b : Label T) (l : List (Label T)) :
      ∀ᵐ v ∂vol6, v ∉ sweep m b l w '' badSource b l := by
    exact ae_iff.mpr (by simp only [not_not]; exact image_null m b l w)
  filter_upwards [ae_all_iff.mpr fun b => ae_all_iff.mpr fun l => hh b l] with v h
  intro u hu s hs
  obtain ⟨a,x,z,hx,he⟩ := hex u hu
  refine ⟨hu,a,x,z,hx,he,?_⟩
  by_cases hn : clearSide T (fun l => x (-l))
  · exact Or.inr hn
  left
  obtain ⟨b,q,p,hp,hq,ho,l,hl,hd,ht⟩ := first_past hx he hu hn
  obtain ⟨v',h₁,h₂,h₃,h₄,h₅,h₆⟩ := source_exists hu s b hp hq ho
  by_contra hnc
  apply h b l
  refine ⟨v',⟨h₁,h₂,?_,by rw [h₃];exact hd⟩,?_⟩
  · rw [h₃]
    exact fun h' => hnc (clear_of_noMore hx (he.symm ▸ ht h'))
  · rw [sweep,h₃,hl,pack_out hu h₄ h₅,h₆,hs]
end Flows.Billiards3D.Section.Polygon.Passage
end
