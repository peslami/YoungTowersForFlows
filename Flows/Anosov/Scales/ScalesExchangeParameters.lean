module

public import Flows.Anosov.Records.RecordsAugmented

/-! # Common disks for both time directions -/

@[expose] public section
open Set Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward}

/-- Exchanged parameters.
Match the disks without identifying the other estimates. -/
def Exchanged (P : Parameters A) (P' : Parameters A.backward) :=
  (∀ U ∈ P.s, exchange U ∈ P'.s) ∧
    ∀ W ∈ P'.s, ∃ U ∈ P.s, exchange U = W

/-- Preservation of measured boxes.
Transport each member of the original family. -/
theorem Exchanged.measured [MeasurableSpace M] {μ : Measure M}
    (h : Exchanged P P') (hb : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U)) :
    ∀ W ∈ P'.s, Nonempty (MeasuredBox μ W) := by
  intro W hW
  obtain ⟨U,hU,rfl⟩ := h.2 W hW
  exact (hb U hU).map exchange_measured

/-- Reversed parameters.
Build the estimates on the exchanged atlas. -/
theorem exchange_parameters {η : ℝ} (he : 0 < η) (he' : η ≤ 1)
    (hd : ∀ U ∈ P.s, ∀ p ∈ U.outerBox, DiskAt A η U.b p) :
    ∃ P' : Parameters A.backward, Exchanged P P' := by
  classical
  obtain ⟨_,hv,_,β,hβ,hβ',hu,hs,hD⟩ := regular_reverse P.s he he' P.cover hd
  let t := P.s.image exchange
  have hW (W : Passage.Box A.backward) (hw : W ∈ t) :
      ∃ U ∈ P.s, exchange U = W := Finset.mem_image.mp hw
  have hc (p : M) : ∃ W ∈ t, p ∈ W.core := by
    obtain ⟨U,hU,hp⟩ := P.cover p
    exact ⟨exchange U,Finset.mem_image_of_mem exchange hU,(exchange_regions U).1.symm ▸ hp⟩
  have hd' (W : Passage.Box A.backward) (hw : W ∈ t) :
      ∀ p ∈ W.outerBox, DiskAt A.backward β W.b p := by
    obtain ⟨U,hU,rfl⟩ := hW W hw
    exact hD _ (hv U hU)
  obtain ⟨D,hE,_⟩ := parameters_for hβ hβ' hu hs t (P.nonempty.image _) hc hd'
  refine ⟨D,?_⟩
  rw [Exchanged,hE]
  exact ⟨fun _ h => Finset.mem_image_of_mem _ h,hW⟩

/-- Paired covers.
Retain the narrow cover and obtain estimates for the reversed disks. -/
theorem exchanged_cover (A : Flow M) :
    ∃ (P : Parameters A) (P' : Parameters A.backward)
      (t : Finset (Passage.Box A)) (L : ℝ), 0 < L ∧ t ⊆ P.s ∧
      (∀ U ∈ t, L ≤ U.r) ∧ (∀ p : M, ∃ U ∈ t, p ∈ U.core) ∧
      Narrow P.s L ∧ Exchanged P P' := by
  obtain ⟨η,L,s,t,he,he',hu,hs,hL,hn,ht,hb,hc,hw,hD⟩ := enlarged_atlas A
  have hf (p : M) : ∃ U ∈ s, p ∈ U.core := by
    obtain ⟨U,hU,hp⟩ := hc p
    exact ⟨U,ht hU,hp⟩
  obtain ⟨P,rfl,_⟩ := parameters_for he he' hu hs s (hn.mono ht) hf hD
  obtain ⟨P',hP'⟩ := exchange_parameters (P := P) he he'.le hD
  exact ⟨P,P',t,L,hL,ht,hb,hc,hw,hP'⟩

end Flows.Anosov.Scales
