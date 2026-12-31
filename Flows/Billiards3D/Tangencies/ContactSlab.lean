import Flows.Billiards3D.Tangencies.Contact
import Flows.Billiards3D.Tangencies.FluxSlab

/-! # Vanishing signed slab tests with an actual flight mark -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

/-- Both endpoints are included, even if the limiting velocity does not turn. -/
def Grazes (T : Table) (x : Positions) (i : ℤ) (b : Label T) : Prop :=
  ∃ t ∈ Icc 0 (length x i), ‖x i + t • velocity x i - T.ctr b.1 b.2‖ = T.radius b.1 ∧
    ⟪velocity x i,x i + t • velocity x i - T.ctr b.1 b.2⟫ = 0

theorem Converges.subseq (h : Converges a x z) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Converges (a ∘ φ) x z :=
  ⟨fun i => (h.position i).comp hφ.tendsto_atTop,
   fun i => hφ.tendsto_atTop.eventually (h.label i)⟩

/-- A supporting line may touch the sphere beyond the end of the flight.
The closed-leg witness excludes this case. -/
theorem Converges.grazing_of_slab {b : Label T} {s : ℕ → ℝ} (h : Converges a x z)
    (hs : Tendsto s atTop (𝓝 0))
    (ht : ∀ n, |tanH (T.ctr b.1 b.2) (T.radius b.1) ((a n).col i)| < s n ∧
      (a n).col i ∈ closeFlight b (s n)) :
    Grazes T x i b := by
  let o := T.ctr b.1 b.2
  let r := T.radius b.1
  have hH : tanH o r (state x i) = 0 := by
    have hm : Continuous (tanH o r) := by unfold tanH tanPerp tanS; fun_prop
    have hc := ((hm.tendsto (state x i)).comp (h.state_limit i)).abs
    exact abs_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto' hc hs fun n => (ht n).1.le) (abs_nonneg _))
  choose t htime hd using fun n => (closeFlight_iff (i := i) (a n)).mp (ht n).2
  have hlast : ∀ᶠ n in atTop, t n ∈ Icc 0 (length x i + 1) := by
    filter_upwards [(h.time i).eventually (gt_mem_nhds (show length x i < length x i + 1 by
      linarith))] with n hn
    exact ⟨(htime n).1,(htime n).2.trans (le_of_lt hn)⟩
  obtain ⟨u,hu,φ,hφ,ht'⟩ := isCompact_Icc.tendsto_subseq' hlast.frequently
  have hl := h.subseq hφ
  have hu' : u ∈ Icc 0 (length x i) :=
    ⟨hu.1,le_of_tendsto_of_tendsto' ht' (hl.time i) (fun n => (htime _).2)⟩
  have htop : ‖x i + u • velocity x i - o‖^2 - r^2 ≤ 0 :=
    le_of_tendsto_of_tendsto' ((((hl.position i).add (ht'.smul (hl.direction i))).sub
      (tendsto_const_nhds (x := o))).norm.pow 2 |>.sub (tendsto_const_nhds (x := r^2)))
      (hs.comp hφ.tendsto_atTop) (fun n => (hd _).le)
  have hr := Table.mem_config_iff.mp (h.outside i hu') b.1 b.2
  have he : ‖x i + u • velocity x i - o‖ = r :=
    le_antisymm ((sq_le_sq₀ (norm_nonneg _) (T.radius_pos b.1).le).mp (sub_nonpos.mp htop)) hr
  refine ⟨u,hu',he,?_⟩
  have hv : ‖(state x i).2‖ = 1 := velocity_unit (h.positive _)
  have hH' : tanH o r (flow0 u (state x i)) = 0 := by rw [tanH_flow0 hv,hH]
  rw [tanH_eq (show ‖(flow0 u (state x i)).2‖ = 1 from hv)] at hH'
  change ‖x i + u • velocity x i - o‖^2 - ⟪x i + u • velocity x i - o,velocity x i⟫^2 - r^2 = 0 at hH'
  rw [he,real_inner_comm] at hH'
  exact sq_eq_zero_iff.mp (by change ⟪velocity x i,x i + u • velocity x i - o⟫^2 = 0; linarith)

end Flows.Billiards3D.Section.Polygon
end
