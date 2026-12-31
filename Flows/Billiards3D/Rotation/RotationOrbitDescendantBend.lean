import Flows.Billiards3D.Transport.TransportSection
import Flows.Billiards3D.Fronts.FrontCurvature

/-! # Lipschitz control of the curvature on the shifted section -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Angular
variable {T : Table} {P : Params} {m : StdPair} {K : ℝ} {u v : E2}

/-- Two inverse flights.
For arbitrary vectors the curvature identities hold in both directions.
The section curvature bound controls the reverse displacement. -/
theorem sectionK_flights (ha : T.Adm P) (hm : T.IsPair P m) (hu : u ∈ m.D)
    (w : E3) :
    let B := sectionK T P m u
    let t := height T P m u
    ‖B w‖ ≤ P.sf⁻¹*‖w‖ ∧
      B (w-t • m.B u w) = m.B u w ∧
      m.B u (w+t • B w) = B w := by
  intro B t
  obtain ⟨_,_,_,hb,he⟩ := hm.B_section ha hu
  obtain ⟨_,_,hp⟩ := (hm.hasPast ha).past u hu
  have ht := hp.isUnit (P.sf_pos.le.trans hp.le)
  have hs := hp.isUnit P.sf_pos.le
  refine ⟨(norm_apply_le_opN _ w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),?_,?_⟩
  · have hx := (Uop_Uop_sub ht hs).1
    rw [← hp.curv] at hx
    change Uop (P.sf-T.back (m.phase u)) (m.B u : Mat) _ = _
    rw [show t = -(P.sf-T.back (m.phase u)) by simp [t,height],neg_smul,sub_neg_eq_add]
    exact Uop_apply_add hx _
  · have hx := (Uop_Uop_sub hs ht).1
    rw [← (hp.flat P.sf_pos).2] at hx
    change (m.B u : Mat) _ = _
    rw [← he]
    exact Uop_apply_add hx _

/-- Difference of section curvatures.
Move the vector to the second graph and compare both graph operators
there. Only the two actual flight times enter this identity. -/
theorem sectionK_sub (ha : T.Adm P) (hm : T.IsPair P m)
    (hu : u ∈ m.D) (hv : v ∈ m.D) (w : E3) :
    let A := sectionK T P m u
    let B := sectionK T P m v
    let t := height T P m u
    let s := height T P m v
    let y := w+s • B w
    let z := m.B u y-m.B v y
    A w-B w = z+t • A z+(t-s) • A (B w) := by
  intro A B t s y z
  have he : m.B v y = B w := (sectionK_flights ha hm hv w).2.2
  have hx : A (y-t • m.B u y) = m.B u y := (sectionK_flights ha hm hu y).2.1
  calc
    A w-B w = A ((y-t • m.B u y)+t • z+(t-s) • B w)-B w := by
      congr 2
      unfold z
      rw [he]
      unfold y
      module
    _ = _ := by
      rw [map_add,map_add,map_smul,map_smul,hx]
      unfold z
      rw [he]
      abel

/-- Uniform Lipschitz bound on the shifted section. -/
theorem sectionK_lip (ha : T.Adm P) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, T.IsPair P m → Lip K m → ∀ u ∈ m.D, ∀ v ∈ m.D,
      ‖sectionK T P m u-sectionK T P m v‖ ≤ C*‖u-v‖ := by
  obtain ⟨M,hm⟩ := charts ha
  have hM := zero_le_one.trans hm.one
  have hs := P.sf_pos
  have ht := P.τmax_pos
  let D := 1+P.τmax*P.sf⁻¹
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D*(2*K*D)+M*(P.sf⁻¹)^2,by positivity,?_⟩
  intro m h hl u hu v hv
  have h₁ : ‖m.B u-m.B v‖ ≤ 2*K*‖u-v‖ := by
    refine (hl _ hu _ hv).trans ((mul_le_mul_of_nonneg_left
      ((h.std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hv hu) hK).trans ?_)
    exact le_of_eq (by ring)
  have h₂ := (hm.bounds _ h _ hu _ hv).1
  have h₃ (x) (hx : x ∈ m.D) (y : E3) :
      ‖height T P m x • sectionK T P m x y‖ ≤ P.τmax*P.sf⁻¹*‖y‖ := by
    obtain ⟨h₄,h₅⟩ := height_bounds ha h hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₄,mul_assoc]
    exact mul_le_mul h₅ (sectionK_flights ha h hx y).1 (norm_nonneg _) ht.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  let y := w+height T P m v • sectionK T P m v w
  let z := m.B u y-m.B v y
  have hy : ‖y‖ ≤ D*‖w‖ := by
    unfold D
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (h₃ v hv w))
  have hz : ‖z‖ ≤ 2*K*‖u-v‖*(D*‖w‖) :=
    ((m.B u-m.B v).le_of_opNorm_le h₁ y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [sub_apply,sectionK_sub ha h hu hv]
  apply (norm_add_le _ _).trans
  have hz' : ‖z+height T P m u • sectionK T P m u z‖ ≤ D*(2*K*‖u-v‖*(D*‖w‖)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz hd)
    unfold D
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (h₃ u hu z))
  rw [norm_smul,Real.norm_eq_abs]
  have hw := (sectionK_flights ha h hu (sectionK T P m v w)).1.trans
    (mul_le_mul_of_nonneg_left (sectionK_flights ha h hv w).1 (by positivity))
  exact (add_le_add hz' (mul_le_mul h₂ hw (norm_nonneg _) (by positivity))).trans
    (le_of_eq (by ring))

end Flows.Billiards3D.Front.Rotation.Transport
