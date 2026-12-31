module

public import Flows.Framework.InvariantDensity.TransferIterates

/-! # Pointwise compactness for a common Hölder estimate

Use compactness on countably many coordinates. The common modulus
then extends the Cauchy condition to every point of the original
space, which need not be compact or complete.
-/

@[expose] public section
open Set Filter Topology TopologicalSpace
namespace Flows.Framework
variable {X : Type*} [MetricSpace X] {ζ D : ℝ}

/-- Pointwise subsequence. Uniformly bounded
functions with a common Hölder estimate admit a subsequence
converging at every point of a separable metric space. -/
theorem holder_subsequence [SeparableSpace X] [Nonempty X]
    (u : ℕ → X → ℝ) (hz : 0 < ζ)
    (hb : ∀ n x, u n x ∈ Icc (-D) D)
    (hh : ∀ n x y, |u n x - u n y| ≤ D * dist x y ^ ζ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → ℝ,
      ∀ x, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
  obtain ⟨a,ha⟩ := exists_dense_seq X
  have hc : IsCompact (univ.pi (fun _ : ℕ => Icc (-D) D)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨b,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := fun n j => u n (a j))
    fun n j _ => hb n _
  have he (x : X) : CauchySeq fun n => u (φ n) x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have ho : IsOpen {y | D * dist x y ^ ζ < ε/3} :=
      isOpen_lt (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
        (fun _ => Or.inr hz.le))) continuous_const
    obtain ⟨j,hj⟩ := ha.exists_mem_open ho ⟨x,by
      simp only [mem_ofPred_eq,dist_self,Real.zero_rpow hz.ne',mul_zero]
      positivity⟩
    change D * dist x (a j) ^ ζ < ε/3 at hj
    have hj' (n : ℕ) : dist (u (φ n) x) (u (φ n) (a j)) < ε/3 := by
      rw [Real.dist_eq]
      exact (hh _ _ _).trans_lt hj
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp ht j).cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hmn : dist (u (φ m) (a j)) (u (φ n) (a j)) < ε/3 := hN m hm n hn
    calc
      _ ≤ dist (u (φ m) x) (u (φ m) (a j)) + dist (u (φ m) (a j)) (u (φ n) x) :=
        dist_triangle _ _ _
      _ < ε := by
        have h := dist_triangle (u (φ m) (a j)) (u (φ n) (a j)) (u (φ n) x)
        rw [dist_comm (u (φ n) (a j)) (u (φ n) x)] at h
        linarith [hj' m,hj' n]
  choose v hv using fun x => cauchySeq_tendsto_of_complete (he x)
  exact ⟨φ,hφ,v,hv⟩

end Flows.Framework
