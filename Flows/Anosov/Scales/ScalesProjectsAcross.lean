module

public import Flows.Anosov.Scales.ScalesProjectionUpper
public import Flows.Anosov.Scales.ScalesArrival

/-! # Crossing the target interval -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {p : ℝ × ℝ} {T r : ℝ}

/-- Projection across a rectangle.
Specify the lifted labels and the stable target interval. -/
structure ProjectsAcross (D : Band P m l) (Q : Band P n l') (T : ℝ) (p : ℝ × ℝ)
    (r i j : ℝ) (J : Set ℝ) : Prop where
  proj : Projects (D.S.W m) Q.U T p r
  outer : ∀ z ∈ ball ((p,(0:ℝ)):Coordinates) r,
    flight A (D.S.W m).b Q.U.b T z ∈ closedBall (0:Coordinates) (2*Q.U.r)
  second : p.2 ∈ closedBall (0:ℝ) (2*(D.S.W m).r)
  stable : ∀ y ∈ Icc D.c D.d, coord D.S.g m y ∈ ball p.2 r ∧
    secondMap A (D.S.W m).b Q.U.b T (p,0) (coord D.S.g m y) ∈ J
  inside : J ⊆ Icc Q.c Q.d
  lift : ∀ v ∈ Icc i j, ∃ x ∈ Icc D.a D.b, coord D.S.f m x ∈ ball p.1 r ∧
    firstMap A (D.S.W m).b Q.U.b T (p,0) (coord D.S.f m x) = v

/-- Both endpoints.
Allow either order of the lifted endpoints. -/
theorem ProjectsAcross.endpoints (h : ProjectsAcross D Q T p r i j J) (hij : i < j) :
    ∃ a b, a < b ∧ Icc a b ⊆ Icc D.a D.b ∧
      coord D.S.f m a ∈ ball p.1 r ∧ coord D.S.f m b ∈ ball p.1 r ∧
      let F := fun x => firstMap A (D.S.W m).b Q.U.b T (p,0) (coord D.S.f m x)
      ((F a = i ∧ F b = j) ∨ (F a = j ∧ F b = i)) := by
  obtain ⟨a,ha,ha',hf⟩ := h.lift i (left_mem_Icc.mpr hij.le)
  obtain ⟨b,hb,hb',hg⟩ := h.lift j (right_mem_Icc.mpr hij.le)
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact ⟨a,b,hlt,Icc_subset_Icc ha.1 hb.2,ha',hb',Or.inl ⟨hf,hg⟩⟩
  · subst b
    exact (hij.ne (hf.symm.trans hg)).elim
  exact ⟨b,a,hgt,Icc_subset_Icc hb.1 ha.2,hb',ha',Or.inr ⟨hg,hf⟩⟩

/-- Carried interval from a projection.
Combine the phase correction and the width estimate. -/
theorem carried_of_projection (P : Parameters A) (H : ℝ) :
    ∃ K > 0, ∀ m n (D : Band P m l) (Q : Band P n l'),
      ∀ T : ℝ, |T| ≤ H → ∀ p r i j J, ProjectsAcross D Q T p r i j J →
      i < j → Icc i j ⊆ Icc Q.a Q.b → ∃ a b, Carried D Q (H+4) K i j J a b := by
  obtain ⟨K,hK,h⟩ := projected_width P H
  refine ⟨K,hK,?_⟩
  intro m n D Q T hT p r i j J hc hij hi
  obtain ⟨a,b,hab,hu,ha,hb,hf⟩ := hc.endpoints hij
  let F := fun x => firstMap A (D.S.W m).b Q.U.b T (p,0) (coord D.S.f m x)
  let G := fun y => secondMap A (D.S.W m).b Q.U.b T (p,0) (coord D.S.g m y)
  change F a = i ∧ F b = j ∨ F a = j ∧ F b = i at hf
  have ha' := hu (left_mem_Icc.mpr hab.le)
  have hb' := hu (right_mem_Icc.mpr hab.le)
  have hx (x) (hx : x ∈ Icc D.a D.b) :=
    (full_coord D.track le_rfl (D.first.ge hx) (D.second (left_mem_Icc.mpr D.ver.le))).1
  refine ⟨a,b,hab,hu,?_,?_,?_⟩
  · have he : j-i = |F b - F a| := by
      rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂,abs_of_pos (sub_pos.mpr hij)]
      rw [h₁,h₂,abs_sub_comm,abs_of_pos (sub_pos.mpr hij)]
    rw [he]
    exact h _ (D.track.2.1 m le_rfl) Q.U Q.member T (abs_le.mp hT).2 p r hc.proj
      hc.outer hc.second _ ha _ hb (hx a ha') (hx b hb')
  · intro y hy
    obtain ⟨hv,hw⟩ := hc.stable y hy
    refine ⟨F a,?_,G y,hc.inside hw,D.arrival hc.proj hT hc.outer ha' hy ha hv⟩
    rcases hf with ⟨h₁,_⟩|⟨h₁,_⟩
    · rw [h₁]; exact hi (left_mem_Icc.mpr hij.le)
    rw [h₁]; exact hi (right_mem_Icc.mpr hij.le)
  intro z hz t ht
  obtain ⟨hz',hz''⟩ := hc.stable z hz
  obtain ⟨ht',ht''⟩ := hc.stable t ht
  refine ⟨G z,hz'',G t,ht'',?_⟩
  rw [D.transport_time ha' hb' hz ht,hc.proj.transport ha hb hz' ht']
  change |(A.coefficients Q.U.b).time (F a) (F b) (G z) (G t)| = _
  rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂,Circulation.Form.reverse_x,abs_neg]

end Flows.Anosov.Scales
