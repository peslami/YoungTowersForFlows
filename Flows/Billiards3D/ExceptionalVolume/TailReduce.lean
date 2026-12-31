import Flows.Billiards3D.ExceptionalVolume.Tail
import Flows.Billiards3D.ExceptionalVolume.Fatou

/-! # Reduction of the exceptional union estimate to fixed-depth signed tests -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {α K h k M ε : ℝ} {ι : Type*}
local notation "X" => E3 × E3
local notation "m" => T.muFlat (offset T)
variable {I : Finset ι} {Q : ι → Set (X)}

variable {A : ℝ → Finset ι → (ι → Set (X)) → Prop} {n₀ : ℕ}

/-- This version needs only an estimate on the original intersection.
There is no periodicity hypothesis on boxes here. -/
theorem exceptional_of_early (hT : T.FiniteHorizon) (ha : 0 < α) (hk : 0 < K)
    (he : 0 < ε) (hm : 0 ≤ M)
    (hc : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ I Q, A h I Q →
      (∀ i ∈ I, MeasurableSet (Q i)) ∧ BoundedOverlap I Q M)
    (hd : ∀ N ≥ n₀, UniformSmall A fun h I Q =>
      (m).real (exceptional m I Q (earlyBad T α (K*h) N) (ε/2) ∩ earlyBad T α (K*h) N)) :
    UniformSmall A fun h I Q => (m).real (exceptional m I Q (rejected T α (K*h)) ε) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  obtain ⟨C,hC,ht⟩ := tail_flux hT ha
  apply exceptional_uniform (early := fun N h => earlyBad T α (K*h) N)
    (late := fun N h => tailBad T α (K*h) (N+1)) he hm hc
    (fun N _ => Eventually.of_forall fun h => split_bad hT α (K*h) N) hd
  apply tail_cutoff (C := C*K) ha
  intro N _
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (ht (K*h) (mul_pos hk hh) N).trans_eq (by ring)

/-- Only the signed tests j = 0,…,N with both directions occur. This is
the full geometric input still needed after changing origins. -/
theorem exceptional_of_moved (hT : T.FiniteHorizon) (ha : 0 < α) (hk : 0 < K)
    (he : 0 < ε) (hm : 0 ≤ M)
    (hc : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ I Q, A h I Q →
      (∀ i ∈ I, MeasurableSet (Q i)) ∧ BoundedOverlap I Q M ∧ (∀ i ∈ I, IsPeriodic (Q i)))
    (hd : ∀ N ≥ n₀, ∀ j ∈ signedIndices N, UniformSmall A fun h I Q =>
      (m).real (movedEarly T α (K*h) j
        (exceptional m I Q (earlyBad T α (K*h) N) (ε/2)))) :
    UniformSmall A fun h I Q => (m).real (exceptional m I Q (rejected T α (K*h)) ε) := by
  refine exceptional_of_early (n₀ := n₀) hT ha hk he hm
    (hc.mono fun _ hx I Q ha' => ⟨(hx I Q ha').1,(hx I Q ha').2.1⟩) ?_
  intro N hN δ hδ
  let J := signedIndices N
  have hj : 0 < (J.card : ℝ) := by
    have h : J.Nonempty := ⟨(0,false),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos _),Finset.mem_univ _⟩⟩
    exact_mod_cast Finset.card_pos.mpr h
  have hw := (eventually_all_finset J).mpr
    (fun j h => hd N hN j h (δ/J.card) (div_pos hδ hj))
  filter_upwards [hc,hw] with h hf hu
  intro I Q hx
  obtain ⟨hq,_,hp⟩ := hf I Q hx
  refine (early_sum hT (measurable_exceptional hq) (periodic_exceptional hp) N).trans
    ((Finset.sum_le_sum (fun j h' => hu j h' I Q hx)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ hj.ne']

end Flows.Billiards3D.Section.Polygon
end
