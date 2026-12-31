module

public import Flows.Anosov.Passages.PassageRegularFlight

/-! # Uniform local modulus on a compact set -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flows.Anosov.Charts
variable {K : Set Coordinates} {F : Coordinates → Coordinates} {η : ℝ}

/-- Control near the compact set.
Choose a finite family of local neighborhoods for the derivative estimate. -/
theorem modulus (hk : IsCompact K) (hn : K.Nonempty)
    (h : ∀ z ∈ K, HolderDerivative η F z) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ z ∈ K, ∀ w, dist z w ≤ δ →
      ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ C * dist z w ^ η := by
  choose c hc hh using fun z : K => (h z z.property).2
  choose r hr hs using fun z : K => Metric.mem_nhds_iff.mp (hh z)
  obtain ⟨s,ht⟩ := hk.elim_finite_subcover (fun z : K => ball z.val (r z/2))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr
      ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩)
  obtain ⟨p,hp⟩ := hn
  obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp (ht hp)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image s r ⟨a,ha⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image s c ⟨a,ha⟩
  refine ⟨r i/2,c j,half_pos (hr i),hc j,?_⟩
  intro z hz w hw
  obtain ⟨k,hk',hz'⟩ := mem_iUnion₂.mp (ht hz)
  have h₀ := mem_ball.mp hz'
  have hm : (z,w) ∈ ball (k.val,k.val) (r k) := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (by change dist z k.val < _; linarith [hr k])
      (by change dist w k.val < _; linarith [hi k hk',dist_triangle w z k.val,dist_comm w z])
  rw [dist_eq_norm]
  exact (hs k hm).trans (mul_le_mul_of_nonneg_right (hj k hk') (by positivity))

end Flows.Anosov.Passage
