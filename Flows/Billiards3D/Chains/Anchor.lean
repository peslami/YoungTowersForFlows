import Flows.Billiards3D.Chains.Link
/-! # Fubini anchors for accepted centers -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

local notation "m" => T.muFlat (offset T)
variable {i : Fin T.k} {F : ((X) × (X)) → ((X) × (X))}

theorem central_mid (hT : T.FiniteHorizon) (hw : w.ball 0 = (i,0)) :
    midState w = w.atSection 0 := by
  simp [midState,periodic,hw,w.shifted hT,tshift,lattice_zero]

theorem chain_subset {μ : Measure (X)} (hq : MeasurableSet Q)
    (h : ∀ᵐ y ∂μ, y ∈ Q → Chain T Y x y) :
    ∃ S ⊆ Q, MeasurableSet S ∧ (∀ᵐ y ∂μ, y ∈ Q → y ∈ S) ∧ ∀ y ∈ S, Chain T Y x y := by
  obtain ⟨N,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Q ∩ Nᶜ,inter_subset_left,hq.inter hm.compl,?_,?_⟩
  · filter_upwards [ae_iff.mpr (show μ {y | ¬ y ∈ Nᶜ} = 0 by simpa using hn)] with y hy hy'
    exact ⟨hy',hy⟩
  intro y hy
  exact (not_not.mp (mt (@hs y) hy.2)) hy.1

theorem anchor (hT : T.FiniteHorizon) (hy : ∀ᵐ x ∂m, x ∈ Y)
    (hE : LimitExchange (i,0) e t α k b B r C F) (hB : 0 < B) (hr : 0 < r)
    (ha : 0 ≤ α) (hk : 0 ≤ k)
    (hrep : ∀ᵐ x ∂m, x ∈ Q → ∃ w : Orbit T, w.ball 0 = (i,0) ∧ w.atSection 0 = x ∧
      e ≤ w.cosine 0)
    (hd : ∀ w u : Orbit T, w.ball 0 = (i,0) → u.ball 0 = (i,0) →
      w.atSection 0 ∈ Q → u.atSection 0 ∈ Q →
      ‖w.q 0-u.q 0‖ ≤ t ∧ ‖w.v 0-u.v 0‖ ≤ t)
    (hp : 0 < (m) (Q \ rejected T α k)) :
    ∃ x ∈ Q \ rejected T α k, ∀ᵐ y ∂m, y ∈ Q \ rejected T α k → Chain T Y x y := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  have he := (ae_restrict_iff' hE.domain).mp (hE.conull Y hy)
  obtain ⟨x,hx,⟨hwrep,hx'⟩,hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae ((hrep.and hy).and (Measure.ae_ae_of_ae_prod he)))
  refine ⟨x,hx,?_⟩
  obtain ⟨w,hw,rfl,hew⟩ := hwrep hx.1
  filter_upwards [hrep,hy,hg] with y hurep hy' hj hyq
  obtain ⟨u,hu,rfl,heu⟩ := hurep hyq.1
  obtain ⟨hq,hv⟩ := hd w u hw hu hx.1 hyq.1
  have ha' := pair_accepted hT ha hk hw hu hx.2 hyq.2 hew heu hq hv
  have hf := hE.identifies w u hw hu ha'
  rw [central_mid hT hw,central_mid hT hu] at ha' hf
  obtain ⟨v,z,hv',hz,hfz⟩ := hf
  have hmem := hj ha'
  rw [hfz,central_mid hT (w:=v) (i:=i) (by simp [hv'.word,splice,hw]),
    central_mid hT (w:=z) (i:=i) (by simp [hz.word,splice,hu])] at hmem
  obtain ⟨h₁,h₂⟩ := hv'.edges (hw.trans hu.symm) hB hr
  exact (Chain.single hx' hmem.1 h₁).trans (.single hmem.1 hy' h₂)
end Flows.Billiards3D.Section.Polygon
end
