import Flows.Billiards3D.Chains.NearbyCharts
/-! # Reconciling the two scale choices -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}

def Ready (T : Table) (m : Fin T.k) (e α K h : ℝ) :=
  ∀ (F G : Frame) (z : Z) (Y : Set (X)), (∀ᵐ x ∂(T.muFlat (offset T)), x ∈ Y) →
    (∀ y ∈ openCube z h, e ≤ ⟪cap G y.2,cap F y.1⟫) →
    0 < ((T.muFlat (offset T))).real (box T m F G (openCube z h) \ rejected T α (K*h)) →
    Full ((T.muFlat (offset T))) (Chain T Y) (box T m F G (openCube z h) \ rejected T α (K*h))

theorem ready (hT : T.FiniteHorizon) (m : Fin T.k) (he : 0 < e) :
    ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Ready T m e α K h := by
  have hw : 0 < chartWidth T m := by unfold chartWidth; have := T.radius_pos m; positivity
  obtain ⟨s,H,hs,_,hex⟩ := uniform_bilateral_exchange hT he hw
  obtain ⟨r,hr,K,hK,d,hd,h⟩ := hex (s/2) (half_pos hs) (by linarith)
  refine ⟨s/2,K,half_pos hs,by linarith,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with h' hh hd'
  change 0 < h' at hh
  obtain ⟨C,B,_,hB,_,hsw⟩ := h h' hh (le_of_lt hd')
  obtain ⟨f,hf⟩ := hsw (m,0)
  intro F G z Y hy hi hp
  have rep : ∀ᵐ x ∂(T.muFlat (offset T)), x ∈ box T m F G (openCube z h') →
      ∃ w : Orbit T, w.ball 0 = (m,0) ∧ w.atSection 0 = x ∧ e ≤ w.cosine 0 := by
    filter_upwards [box_ae F G hT m (openCube z h')] with x hx hx'
    obtain ⟨u,hu,w,hw₁,hw₂,hw₃⟩ := hx hx'
    refine ⟨w,hw₁,hw₃,?_⟩
    rw [Orbit.cosine,← contact_normal]
    change e ≤ ⟪(w.col 0).2,T.nrm (w.col 0).1⟫
    rw [hw₂,show pair F G (T.ctr m 0) (T.radius m) u = coordAt (T:=T) (m,0) F G u from rfl,
      normal_coord]
    exact hi u hu
  obtain ⟨a,_,ha⟩ := anchor hT hy hf hB hr (half_pos hs).le
    (mul_nonneg (by linarith : 0 ≤ K) hh.le) rep
    (fun _ _ h₁ h₂ => close hT hh h₁ h₂)
    (pos_of_ne_zero (fun hz => hp.ne' (by rw [measureReal_def,hz,ENNReal.toReal_zero])))
  exact ⟨a,ha⟩

theorem global_cost (hT : T.FiniteHorizon) (ha : 0 < α) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ((T.muFlat (offset T))).real (rejected T α (K*h)) ≤ C*h := by
  obtain ⟨C,hC,hf⟩ := single_flux hT
  have := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine ⟨2*C*K*(1-exp (-α))⁻¹,by positivity,fun h hh => ?_⟩
  have ht := geometric_tail hT hC hf ha (mul_pos hk hh) 0
  simpa [tailBad,rejected,mul_comm,mul_assoc,mul_left_comm] using ht

end Patch
end Flows.Billiards3D.Section.Polygon
end
