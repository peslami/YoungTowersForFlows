module

public import Flows.Framework.ReturnMaps.HolonomyProduct
public import Flows.Framework.ReturnMaps.MapProofLaw

/-! # Section lengths and the two geometric Jacobian estimates -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework
variable {X Y ι S M : Type*} {F : X → X} {A : ι → Set X}

/-- Labels from a partition. Disjointness is
needed only on the retained domain. -/
theorem futures.unique_of_disjoint
    (h : Pairwise (fun i j => Disjoint (A i ∩ futures F A) (A j ∩ futures F A))) :
    futures.UniqueStrip F A := by
  intro x hx i j hi hj
  exact by_contra fun e => disjoint_left.mp (h e) ⟨hi,hx⟩ ⟨hj,hx⟩

namespace PlaqueJacobian
variable {f : S → S} {p : X × Y → S} {l : ι → ℕ} {e : ι → Y → Y}
    {H : Y → Y → X → ℝ} {K β : ℝ} {D : S → ℝ}

/-- For Proposition 2.9. Product tails and one-step distortion.
On a common cylinder the unstable estimate is required only
along the first return. -/
theorem of_product_steps (hl : ∀ i, 0 < l i)
    (hit : ∀ i x, x ∈ A i → ∀ y, f^[l i] (p (x,y)) = p (F x,e i y))
    (hK : 0 ≤ K) (hb : 0 < β) (hs : β < 1)
    (hd : ∀ (x : futures F A) y j, 0 < D (f^[j] (p (x.val,y))))
    (ht : ∀ (x : futures F A) y v, ∃ t : ℕ → ℝ, t 0 = Real.exp (H y v x.val) ∧
      (∀ m, Tendsto (ratioProduct f D (p (x.val,y)) (p (x.val,v)) m) atTop (𝓝 (t m))) ∧
      (∀ m, 0 < t m) ∧ ∀ m, |Real.log (t m)| ≤ K * β ^ m)
    {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ (x z : futures F A) n, 0 < n →
      (∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z)) →
      ∀ y j, j < l (futures.label x) →
        |Real.log (D (f^[j] (p (x.val,y)))) - Real.log (D (f^[j] (p (z.val,y))))| ≤
          L * β ^ (countSteps l x n - j)) :
    Cocycle F A e (returnLog f p (Real.log ∘ D) l) H (max K (L * (1-β)⁻¹)) β := by
  apply of_steps hl hit hK hb hs _ hL hu
  intro x y v m
  obtain ⟨t,he,ht',hp,h⟩ := ht x y v
  have hr := product_remainder (hd x y) (hd x v) ht' hp h m
  rwa [he,Real.log_exp] at hr

variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace ι]
    [MeasurableSpace Y] [MetricSpace Y] {ψ : BorelFlow M} {P : SectionMap ψ S}

/-- Agreement of section lengths. The first-return
and last-return recursions give the same cylinder length. -/
theorem steps_agree (U : PlaqueSection P (futures F A) Y ι) (hF : U.F = futures.shift)
    (hi : U.label = futures.label) (hl : U.length = l) (x : futures F A) (n : ℕ) :
    U.steps n x = countSteps l x n := by
  have h (v : futures F A) (j : ℕ) :
      U.steps (j+1) v = U.steps j v + U.length (U.label (U.F^[j] v)) := by
    induction j generalizing v with
    | zero => simp [PlaqueSection.steps]
    | succ j ih =>
      rw [PlaqueSection.steps,ih,PlaqueSection.steps,iterate_succ_apply,add_assoc]
  induction n with
  | zero => rfl
  | succ n ih => rw [h,ih,hl,hi,hF,countSteps]

end PlaqueJacobian
end Flows.Framework
