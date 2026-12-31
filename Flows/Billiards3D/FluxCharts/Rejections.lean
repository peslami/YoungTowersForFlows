import Flows.Billiards3D.TangentDirections.RestrictedFlight
import Flows.Billiards3D.FluxCharts.Cutoffs

/-! # Signed rejections, the bilateral guard, and the exponential tail -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

def failsAt (T : Table) (α k : ℝ) (j : ℕ) : Set X :=
  (readFlight T false j ⁻¹' flightBad T (k*scale α j)) ∪
  (readFlight T true j ⁻¹' flightBad T (k*scale α j))

def rejected (T : Table) (α k : ℝ) : Set X := ⋃ j, failsAt T α k j

def earlyBad (T : Table) (α k : ℝ) (N : ℕ) : Set X :=
  ⋃ j ∈ Finset.range (N+1), failsAt T α k j

def tailBad (T : Table) (α k : ℝ) (N : ℕ) : Set X :=
  ⋃ j : ℕ, failsAt T α k (N+j)

theorem bad_meas (hT : T.FiniteHorizon) (α k : ℝ) (j : ℕ) :
    MeasurableSet (failsAt T α k j) := by
  have hm := flightBad_meas hT (k*scale α j)
  exact (hm.preimage (read_meas _ _ _)).union (hm.preimage (read_meas _ _ _))

theorem split_bad (hT : T.FiniteHorizon) (α k : ℝ) (N : ℕ) :
    rejected T α k ⊆ earlyBad T α k N ∪ tailBad T α k (N+1) ∧
    MeasurableSet (earlyBad T α k N) ∧ MeasurableSet (tailBad T α k (N+1)) := by
  refine ⟨?_,MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => bad_meas hT α k j,
    MeasurableSet.iUnion fun _ => bad_meas hT α k _⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  by_cases h : j ≤ N
  · exact Or.inl (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),hj⟩)
  exact Or.inr (mem_iUnion.mpr ⟨j-(N+1),by rwa [Nat.add_sub_of_le (by omega : N+1 ≤ j)]⟩)

theorem accepted_iff (hT : T.FiniteHorizon) (w : Orbit T) :
    w.atSection 0 ∉ rejected T α k ↔ bothMargins w α k := by
  simp only [rejected,failsAt,mem_iUnion,mem_union,mem_preimage,read_on_orbit hT,
    atSection_bad hT,shift_margins,not_exists,not_or,not_not]
  exact Iff.rfl

theorem accepted_all (hT : T.FiniteHorizon) (ha : 0 ≤ α) (hk : 0 ≤ k)
    (hw : w.atSection 0 ∉ rejected T α k) : allMargins w α k :=
  both_to_all ha hk ((accepted_iff hT w).mp hw)

theorem pair_accepted (hT : T.FiniteHorizon) (ha : 0 ≤ α) (hk : 0 ≤ k)
    (hw : w.ball 0 = o) (hu : u.ball 0 = o)
    (hw' : w.atSection 0 ∉ rejected T α k) (hu' : u.atSection 0 ∉ rejected T α k)
    (he : e ≤ w.cosine 0) (he' : e ≤ u.cosine 0)
    (hp : ‖w.q 0-u.q 0‖ ≤ t) (hv : ‖w.v 0-u.v 0‖ ≤ t) :
    (midState w,midState u) ∈ allDepths o e t α k :=
  (bilateral_guards hw hu).mpr ⟨he,he',hp,hv,accepted_all hT ha hk hw',accepted_all hT ha hk hu'⟩

theorem geometric_tail (hT : T.FiniteHorizon) {C : ℝ} (hc : 0 < C)
    (hf : ∀ s : ℝ, 0 < s → T.muFlat (offset T) (flightBad T s) ≤ ENNReal.ofReal (C*s))
    (ha : 0 < α) (hk : 0 < k) (N : ℕ) :
    (T.muFlat (offset T)).real (tailBad T α k N) ≤
      2*C*k*(1-exp (-α))⁻¹*exp (-α*N) := by
  let b := 2*C*k*exp (-α*N)
  have hb : 0 < b := by unfold b; positivity
  have hp := exp_pos (-α)
  have hq := exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hh := (hasSum_geometric_of_lt_one hp.le hq).mul_left b
  have h : T.muFlat (offset T) (tailBad T α k N) ≤ ENNReal.ofReal (b*(1-exp (-α))⁻¹) := by
    rw [← hh.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hh.summable]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
    let m := k*scale α (N+j : ℕ)
    have hm : 0 < m := mul_pos hk (scale_pos _ _)
    refine (measure_union_le _ _).trans ?_
    rw [read_mass hT _ _ (flightBad_meas hT _) (flightBad_periodic hT _),
      read_mass hT _ _ (flightBad_meas hT _) (flightBad_periodic hT _)]
    refine (add_le_add (hf _ hm) (hf _ hm)).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_pos hc hm).le (mul_pos hc hm).le]
    congr 1
    unfold m scale b
    rw [Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ ((N+j:ℕ):ℝ)),Nat.cast_add,
      mul_add,exp_add,mul_comm (-α) (j:ℝ),exp_nat_mul]
    ring
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by have := sub_pos.mpr hq; positivity)]
  unfold b
  ring

end Flows.Billiards3D.Section.Polygon
end
