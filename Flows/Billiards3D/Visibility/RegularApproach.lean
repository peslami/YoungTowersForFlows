import Flows.Billiards3D.Visibility.AngularPerturbation
import Flows.Billiards3D.Visibility.FlightPos
/-! # Converting angular perturbations into positive-measure transitions -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

theorem outgoing_angle (hx : x ∈ T.MPos) (ha : x ∈ T.onO a) :
    0 < ⟪x.2,x.1-T.ctr a.1 a.2⟫ := by
  obtain ⟨_,i,d,hs,hi⟩ := hx
  have he : (i,d) = a := Table.obstacle_unique hs ha
  exact he ▸ hi

theorem can_depart (hp : ‖x.2‖ = 1) (ha : x ∈ T.onO a)
    (hi : ⟪x.2,x.1-T.ctr a.1 a.2⟫ = 0) :
    ∃ᶠ p in 𝓝 x.2, 0 < ⟪(aim x p).2,x.1-T.ctr a.1 a.2⟫ := by
  let u := x.1-T.ctr a.1 a.2
  have hu : 0 < ‖u‖ := (T.radius_pos a.1).trans_eq (show ‖u‖ = T.radius a.1 from ha).symm
  have ht : Tendsto (fun t : ℝ => x.2+t • u) (𝓝[>] 0) (𝓝 x.2) := by
    have c : Continuous (fun t : ℝ => x.2+t • u) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  intro hn
  obtain ⟨t,ht',h₁,h₂⟩ := ((pos.and ((ht.eventually hn).and
    (ht.eventually (eventually_ne_nhds (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))))))).exists
  apply h₁
  change (0:ℝ) < t at ht'
  change 0 < ⟪direct (x.2+t • u),u⟫
  rw [direct,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    show ⟪x.2,u⟫ = 0 from hi,zero_add]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr h₂)) (mul_pos ht' (pow_pos hu 2))

theorem approach (hT : T.FiniteHorizon) (hp : ‖x.2‖ = 1) (ha : x ∈ T.onO a)
    (ht : 0 < gate b x) (D : Set (Label T))
    (hg : ∀ t ∈ Icc 0 (gate b x), ∀ d : Label T, touch d x t → d ∈ D)
    (hf : ∃ᶠ p in 𝓝 x.2, 0 < ⟪(aim x p).2,x.1-T.ctr a.1 a.2⟫ ∧
      test b (aim x p) < 0 ∧ ∀ d ∈ D, d ≠ a → d ≠ b → 0 < test d (aim x p)) :
    Transition T a.1 b.1 := by
  have huu := tube D (gate b) (gate_cont _) ht hg
  have hh : Tendsto (aim x) (𝓝 x.2) (𝓝 x) :=
    by simpa only [aim_self hp] using (aim_diff hp).continuousAt.tendsto
  obtain ⟨p,⟨hi,hb,hd⟩,hn,hg',ht'⟩ := (hf.and_eventually
    ((eventually_ne_nhds (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))).and
      (hh.eventually (huu.and ((gate_cont b).continuousAt.eventually_const_lt ht))))).exists
  have hy : ‖(aim x p).2‖ = 1 := direct_norm hn
  have h₁ : aim x p ∈ T.MPos := ⟨hy,a.1,a.2,ha,hi⟩
  have h₂ : aim x p ∈ T.onO a := ha
  have h₃ := first_entry hy ht' hb
  have hw : T.NoTang (aim x p) ∧ T.F (aim x p) ∈ T.onO b := by
    apply h₃
    intro t ht₁ ht₂ d he
    by_contra hne
    have hda : d ≠ a := by rintro rfl;exact leaves hy h₂ hi.le ht₁ he
    have hpos := hd d (hg' t ⟨ht₁.le,ht₂.le⟩ d he) hda hne
    have e := norm_line_sq (c:=T.ctr d.1 d.2) (r:=T.radius d.1) hy t
    unfold touch at he
    rw [he] at e
    unfold test at hpos
    nlinarith [sq_nonneg (t+tanS (T.ctr d.1 d.2) (aim x p))]
  exact transition_of_regular hT h₁ h₂ hw.1 hw.2

end Visibility
end Flows.Billiards3D.Section.Polygon
end
