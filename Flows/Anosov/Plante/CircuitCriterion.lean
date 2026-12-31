module

public import Flows.Anosov.Plante.CircuitVanishing
public import Flows.Anosov.Geometry.BoxPrescribed

/-! # Nonzero circuits and joint integrability -/

@[expose] public section
open Manifold Bundle Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Exclusion of nonzero circuits.
Joint leaves give local primitives and hence zero circulation throughout each disk. -/
theorem JointlyIntegrable.no_circuit (h : A.JointlyIntegrable) : ¬ A.SmallCircuit := by
  rintro ⟨b,x,x',y,y',p,q,r,s,p',hb,hx,hy,h₁,h₂,h₃,h₄,he,hne⟩
  obtain ⟨d,e,l,hd,he',hl,ht⟩ := hb.1
  let I := Ioo (-d) d
  let J := Ioo (-e) e
  have hI : OrdConnected I := ordConnected_Ioo
  have hJ : OrdConnected J := ordConnected_Ioo
  have hm : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target :=
    fun u hu => by rw [ht]; exact ⟨hu,neg_neg_of_pos hl,hl⟩
  have hr := (hb.continuous_coefficients hm).regular hI hJ
  have hc := hr.closed_of_primitive hI.isPreconnected hJ.isPreconnected
    (fun z hz => hb.primitive_of_joint h (hm z hz))
  have hs {L} {a b' u v} (hs : StrongSide b L a b' u v) : u ∈ I ×ˢ J := by
    obtain ⟨γ,_,_,_,hg,_⟩ := hs
    obtain ⟨h₀,hp⟩ := hg 0 ⟨le_rfl,zero_le_one⟩
    simp only [sub_zero,one_smul,zero_smul,add_zero] at hp
    have hz := b.map_source h₀
    rw [ht] at hz
    rw [← hp]
    exact hz.1
  have ha := hs h₁
  have hb' := hs h₃
  rw [hb.circulation h₁ h₂ h₃ h₄,hc x ha.1 x' hb'.1 y ha.2 y' hb'.2,A.zero] at he
  exact hne he

/-- Circuit criterion under box coverage.
Combine the two implications for a cover by adapted charts. -/
theorem circuit_iff_not_joint (ha : A.HasBoxes) : A.SmallCircuit ↔ ¬ A.JointlyIntegrable :=
  ⟨fun hc h => h.no_circuit hc,fun h => Classical.byContradiction (fun hn => h (joint_of_no_circuit ha hn))⟩


/-- Coverage by adapted boxes.
Use the adapted chart centered at each point supplied by regularity. -/
theorem hasBoxes (A : Flow M) : A.HasBoxes := by
  obtain ⟨_,_,_,_,_,h⟩ := A.regular_boxes
  intro p
  obtain ⟨_,d,hd,hp,_⟩ := h p
  exact ⟨d,hd.adapted,hp⟩

/-- Geometric circuit criterion.
The two strong foliations are jointly integrable exactly when
all small circuits close. -/
theorem small_iff_not_joint (A : Flow M) : A.SmallCircuit ↔ ¬ A.JointlyIntegrable :=
  circuit_iff_not_joint A.hasBoxes

end Flows.Anosov.Flow
