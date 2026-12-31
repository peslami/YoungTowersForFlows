import Flows.Billiards3D.Transport.TransportCoordinates

/-! # Lipschitz bounds for the displacement readout -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}
open History
variable {U : Bounds}

local notation "Read" => E3 →L[ℝ] E2

/-- Uniform Lipschitz bounds for two shifted inputs. -/
theorem readout_inputs (U : Bounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : StdPair, U.T.IsPair U.P m → Lip U.K m →
      LipschitzOnWith (Real.toNNReal C) (height U.T U.P m) m.D ∧
      LipschitzOnWith (Real.toNNReal C) (sectionK U.T U.P m) m.D := by
  obtain ⟨A,hA⟩ := charts U.adm
  obtain ⟨B,hB,h⟩ := sectionK_lip U.adm U.nonneg.1
  have ha : 0 ≤ max A B := hB.trans (le_max_right _ _)
  refine ⟨max A B,ha,?_⟩
  intro m hm hl
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ ha]
    exact (hA.bounds m hm u hu v hv).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ ha]
  exact (h m hm hl u hu v hv).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Norm of the shifted projection. -/
theorem shift_norm {T : Table} {P : Params} {m : StdPair} {u : E2}
    (ha : T.Adm P) (hm : T.IsPair P m) (hu : u ∈ m.D) :
    ‖Chart.shift (Chart.readout m.toStdGraph,height T P m u,sectionK T P m u)‖ ≤
      1 + P.τmax*P.sf⁻¹ := by
  have ht := height_bounds ha hm hu
  have hs := P.sf_pos
  have he := P.τmax_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := Chart.readout_norm m.toStdGraph
  refine ((Chart.readout m.toStdGraph).le_of_opNorm_le h
    (v + height T P m u • sectionK T P m u v)).trans ?_
  rw [one_mul,add_mul,one_mul,mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_mul ht.2 (sectionK_flights ha hm hu v).1 (norm_nonneg _) he.le

/-- A common bound for both coordinate systems. -/
theorem readout_bound (U : Bounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
      ∀ {k ψ S R}, D.Coordinates U l k ψ S R →
      LocallyLipschitzOn S R ∧ (∀ u ∈ S, ‖R u‖ ≤ C) ∧
      ∀ᵐ u ∂volume, u ∈ S → DifferentiableAt ℝ R u ∧ ‖fderiv ℝ R u‖ ≤ C := by
  obtain ⟨A,ha,hh⟩ := Transverse.along_bound
  obtain ⟨B,hb,hinput⟩ := readout_inputs U
  obtain ⟨M,hm,hshift⟩ := Chart.shift_bound U.P.τmax U.P.sf⁻¹
  let C := max (max A (A*U.L)) (max (1+U.P.τmax*U.P.sf⁻¹) (M*B))
  have h₁ : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : A*U.L ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : 1+U.P.τmax*U.P.sf⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : M*B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,ha.trans h₁,?_⟩
  intro D h l hl k ψ S R hR
  rcases hR with ⟨rfl,rfl,rfl,rfl⟩|⟨m,hf,rfl,rfl⟩
  · let f := fun x => Transverse.along D.F (slope D.g (l • D.a) x)
    have hs (x) (hx : x ∈ ball D.z D.δ) :
        DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ A ∧ ‖fderiv ℝ f x‖ ≤ A*U.L :=
      hh _ _ _ _ _ (Rotation.inside (h.regular.small _ hx)
        ((h.inside (p := (x,l)) hl).le.trans (h.aperture.2.trans h.radius.2)))
        ((h.regular.smooth _ hx).1.differentiableAt one_ne_zero) (h.regular.bound _ hx)
    have hlip : LipschitzOnWith ⟨C,ha.trans h₁⟩ f (ball D.z D.δ) :=
      (convex_ball D.z D.δ).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.2.trans h₂)
    exact ⟨fun {_} _ => ⟨_,_,self_mem_nhdsWithin,hlip⟩,fun x hx => (hs x hx).2.1.trans h₁,
      .of_forall fun x hx => ⟨(hs x hx).1,(hs x hx).2.2.trans h₂⟩⟩
  have hp := hf.pair
  rw [h.table,h.params] at hp ⊢
  obtain ⟨ht,hk⟩ := hinput m hp hf.curvature
  have hn x (hx : x ∈ m.D) : m.D ∈ 𝓝 x := hf.change.domain.mem_nhds hx
  refine ⟨?_,fun x hx => (shift_norm U.adm hp hx).trans h₃,?_⟩
  · intro x hx
    have hd : ContDiff ℝ 1 Chart.shift :=
      contDiff_fst.clm_comp (contDiff_const.add (contDiff_snd.fst.smul contDiff_snd.snd))
    have hd' : LocalLip (fun v =>
        (Chart.readout m.toStdGraph,height U.T U.P m v,sectionK U.T U.P m v)) x :=
      ⟨m.D,hn x hx,_,(LipschitzWith.const _).lipschitzOnWith.prodMk (ht.prodMk hk)⟩
    obtain ⟨s,hs,A,hA⟩ := hd'.post hd
    exact ⟨_,s,mem_nhdsWithin_of_mem_nhds hs,hA⟩
  filter_upwards [ht.ae_differentiableWithinAt_of_mem (μ := volume),
    hk.ae_differentiableWithinAt_of_mem (μ := volume)] with x htx hkx
  intro hx
  have hs := U.P.sf_pos
  have hK : ‖sectionK U.T U.P m x‖ ≤ U.P.sf⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => (sectionK_flights U.adm hp hx v).1)
  have ht' := height_bounds U.adm hp hx
  have h₅ := norm_fderiv_le_of_lipschitzOn ℝ (hn x hx) ht
  have h₆ := norm_fderiv_le_of_lipschitzOn ℝ (hn x hx) hk
  rw [Real.coe_toNNReal _ hb] at h₅ h₆
  obtain ⟨hw,_,hu⟩ := hshift m.toStdGraph _ _ x B ((abs_of_nonneg ht'.1).trans_le ht'.2) hK
    ((htx hx).differentiableAt (hn x hx)) ((hkx hx).differentiableAt (hn x hx)) h₅ h₆
  exact ⟨hw,hu.trans h₄⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
