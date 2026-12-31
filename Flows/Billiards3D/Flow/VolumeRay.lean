import Flows.Billiards3D.Flow.Flight

/-! # VolumeRay -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
/-- Free cell. Exclude the scatterers in the half-open cube. -/
def freeCell (T : Table) : Set E3 :=
  {q | (∀ i, 0 ≤ q i ∧ q i < 1) ∧ q ∉ T.scatterers}

/-- Volume on the lifted cell. Normalize volume and area separately. -/
def flowVolume (T : Table) : Measure (E3 × E3) :=
  let m := (volume : Measure E3).restrict (freeCell T)
  ((m univ)⁻¹ • m).prod ((area univ)⁻¹ • area)

local notation "Ω" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

local notation "Ob" => Fin T.k × (Fin 3 → ℤ)

/-- Exit coordinate along an oriented line. -/
def leave (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) (y : Ω) :=
  -tanS (T.ctr a.1 a.2) y + √(-tanH (T.ctr a.1 a.2) (T.radius a.1) y)

/-- Segment. -/
def segment (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) (y : Ω) :=
  Ioo (leave T a y) (leave T a y + T.tau1 (T.exitO a y))

/-- Backward position. -/
theorem backward_position (x : Ω) (s u : ℝ) :
    (negLine (flow0 s x)).1 + u • (negLine (flow0 s x)).2 = x.1 + (s-u) • x.2 := by
  simp [negLine,flow0,add_smul,sub_eq_add_neg,add_assoc]

/-- Reversing an open segment. -/
theorem reverse_segment {x : Ω} {s : ℝ} (hx : x ∈ T.Omega)
    (hs : s ∈ Ioo 0 (T.tau1 x)) :
    ∀ i z u, T.IsCol (negLine (flow0 s x)) i z u → s ≤ u := by
  rintro i z u ⟨hu,h₁,h₂⟩
  by_contra! h
  rw [backward_position] at h₁ h₂
  have he := contact_tangent hx (sub_pos.mpr h)
    (fun hc => by linarith [hc.2,hs.2]) h₁
  change ⟪-x.2,x.1 + (s-u) • x.2 - T.ctr i z⟫ < 0 at h₂
  rw [inner_neg_left,he] at h₂
  simp at h₂

/-- Exit time. -/
theorem exit_time {a : Ob} {y : Ω} {u : ℝ} (hp : ‖y.2‖ = 1)
    (h₁ : ‖y.1 + u • y.2 - T.ctr a.1 a.2‖ = T.radius a.1)
    (h₂ : 0 < ⟪y.2,y.1 + u • y.2 - T.ctr a.1 a.2⟫) :
    y ∈ T.meetsO a ∧ leave T a y = u := by
  obtain ⟨h,h'⟩ := eq_exitAt hp h₁ h₂
  refine ⟨h,?_⟩
  have he : y.1 + u • y.2 = y.1 + leave T a y • y.2 := congrArg Prod.fst h'
  have hn : y.2 ≠ 0 := by intro h; simp [h] at hp
  exact (smul_left_injective ℝ hn (add_left_cancel he)).symm

/-- Past hit. -/
theorem past_hit {a : Ob} {y : Ω} {t : ℝ} (hp : ‖y.2‖ = 1)
    (hy : y ∈ T.meetsO a) (ht : t ∈ segment T a y) :
    T.IsCol (negLine (flow0 t y)) a.1 a.2 (t - leave T a y) ∧
    T.tau1 (negLine (flow0 t y)) = t - leave T a y ∧ (flow0 t y).1 ∈ T.config := by
  have hx := M_subset_Omega (MPos_subset_M (exitO_mem hp hy))
  have hs : t - leave T a y ∈ Ioo 0 (T.tau1 (T.exitO a y)) :=
    ⟨sub_pos.mpr ht.1,by linarith [show t < leave T a y + T.tau1 (T.exitO a y) from ht.2]⟩
  have he : flow0 (t-leave T a y) (T.exitO a y) = flow0 t y := by
    change flow0 _ (flow0 (leave T a y) y) = _
    rw [flow0_flow0,add_sub_cancel]
  have hc : T.IsCol (negLine (flow0 t y)) a.1 a.2 (t-leave T a y) := by
    refine ⟨hs.1,?_⟩
    rw [backward_position,sub_sub_cancel]
    obtain ⟨h₁,h₂⟩ := exitAt_spec (T.radius_pos a.1) hp hy
    exact ⟨h₁,by change ⟪-y.2,_⟫ < 0; rw [inner_neg_left]; exact neg_neg_of_pos h₂⟩
  have hf := flow0_mem_Omega hx hs.1.le (fun h => hs.2.not_ge h.2)
  rw [he] at hf
  refine ⟨hc,le_antisymm (tau1_le hc) ?_,hf.1⟩
  obtain ⟨i,z,hz⟩ := isCol_tau1 (show T.HasCol (negLine (flow0 t y)) from ⟨_,_,_,hc⟩)
  have hr := reverse_segment hx hs
  rw [he] at hr
  exact hr i z _ hz

end Flows.Billiards3D.Volume
