module

public import Flows.Framework.ReturnMaps.HolonomyCocycle

/-! # Stable holonomy expressed by products of Jacobian ratios -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
open Tower
variable {S X Y ι : Type*} {F : X → X} {A : ι → Set X} {e : ι → Y → Y}
    {f : S → S} {p : X × Y → S} {l : ι → ℕ} {φ : S → ℝ}
    {H : Y → Y → X → ℝ} {K β : ℝ}
variable {D : S → ℝ} {a b : S}

/-- Finite product on a stable pair. The
Jacobian at the second point is divided by the Jacobian at the
first point, beginning at the specified section step. -/
noncomputable def ratioProduct (f : S → S) (D : S → ℝ) (a b : S) (m n : ℕ) :=
  ∏ j ∈ Finset.range n, D (f^[m+j] b) / D (f^[m+j] a)

/-- Finite head. The product starting at zero
is the exponential of the finite logarithmic ratio. -/
theorem product_exp (ha : ∀ j, 0 < D (f^[j] a)) (hb : ∀ j, 0 < D (f^[j] b)) (n : ℕ) :
    ratioProduct f D a b 0 n =
      Real.exp (ratioSum f (Real.log ∘ D) a b n) := by
  rw [ratioSum,elapsed_eq,elapsed_eq,← Finset.sum_sub_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  simp only [zero_add,comp_apply,Real.exp_sub,Real.exp_log (ha j),Real.exp_log (hb j)]

/-- Infinite tail. Removing a finite head
divides the original limiting product by that head. Only limits
of the ordered finite products are used. -/
theorem product_split {t : ℕ → ℝ}
    (ht : ∀ m, Tendsto (ratioProduct f D a b m) atTop (𝓝 (t m))) (m : ℕ) :
    t 0 = ratioProduct f D a b 0 m * t m := by
  refine tendsto_nhds_unique_of_eventuallyEq ((ht 0).comp (tendsto_add_atTop_nat m))
    (tendsto_const_nhds.mul (ht m)) ?_
  exact Eventually.of_forall fun n => by
    simp only [comp_apply,ratioProduct,zero_add,add_comm n m,Finset.prod_range_add]

/-- Logarithmic remainder. The geometric bound
on the logarithm of each limiting tail gives precisely the
additive remainder used for the cocycle. -/
theorem product_remainder (ha : ∀ j, 0 < D (f^[j] a)) (hb : ∀ j, 0 < D (f^[j] b))
    {t : ℕ → ℝ} (ht : ∀ m, Tendsto (ratioProduct f D a b m) atTop (𝓝 (t m)))
    (hp : ∀ m, 0 < t m) (h : ∀ m, |Real.log (t m)| ≤ K * β ^ m) (m : ℕ) :
    |Real.log (t 0) - ratioSum f (Real.log ∘ D) a b m| ≤ K * β ^ m := by
  rw [product_split ht m,product_exp ha hb,Real.log_mul (Real.exp_pos _).ne' (hp m).ne',
    Real.log_exp,add_sub_cancel_left]
  exact h m

/-- Holonomy product criterion. The density at
the initial pair is the limit of the full product. The logarithms
of the limiting tails satisfy the stable estimate in section steps.
Unstable distortion is imposed on the return Jacobian. -/
theorem of_products (hl : ∀ i, 0 < l i)
    (hit : ∀ i x, x ∈ A i → ∀ y, f^[l i] (p (x,y)) = p (F x,e i y))
    (hK : 0 ≤ K) (hb : 0 < β) (hs : β < 1)
    (hd : ∀ (x : futures F A) y j, 0 < D (f^[j] (p (x.val,y))))
    (ht : ∀ (x : futures F A) y v, ∃ t : ℕ → ℝ, t 0 = Real.exp (H y v x.val) ∧
      (∀ m, Tendsto (ratioProduct f D (p (x.val,y)) (p (x.val,v)) m) atTop (𝓝 (t m))) ∧
      (∀ m, 0 < t m) ∧ ∀ m, |Real.log (t m)| ≤ K * β ^ m)
    {L : ℝ} (hu : ∀ (x z : futures F A) n, 0 < n →
      (∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z)) →
      ∀ y, |returnLog f p (Real.log ∘ D) l (futures.label x) x.val y -
        returnLog f p (Real.log ∘ D) l (futures.label z) z.val y| ≤ L * β ^ n) :
    Cocycle F A e (returnLog f p (Real.log ∘ D) l) H (max K L) β := by
  apply of_series hl hit hK hb hs _ hu
  intro x y v m
  obtain ⟨t,he,ht',hp,h⟩ := ht x y v
  have hr := product_remainder (hd x y) (hd x v) ht' hp h m
  rwa [he,Real.log_exp] at hr

end Flows.Framework.PlaqueJacobian
