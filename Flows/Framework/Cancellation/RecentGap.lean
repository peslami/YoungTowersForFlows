module

public import Flows.Framework.Cancellation.RecentTransport

/-! # Recent returns on one unstable plaque -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

variable {δ θ : ℝ}

/-- Square integrability of a discarded profile.
The normalized difference has a common height bound before
and after averaging. -/
theorem loss_square (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n i : ℕ) (η : ℝ) (ht : 0 < t) :
    let U := V.entryLoss B v n i η t
    Measurable (uncurry U) ∧
      Integrable (fun z => uncurry U z ^ 2) ((V.visitMeasure H ε).prod volume) := by
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n i η ht
  obtain ⟨hm',hb'⟩ := V.entryDifference_bounds h hv n (i+1) η ht
  have hf := V.measurable_transport hm 1
  have hu : Measurable (uncurry (V.entryLoss B v n i η t)) := hf.sub hm'
  have hw (z) := (hb ((backward T.B)^[1] z)).translated
    (w := V.transported (V.entryDifference B v n i η t) 1 z)
    (a := -elapsed tail V.previousTime 1 z.2) (Eventually.of_forall fun s => by simp [transported])
  exact ⟨hu,(HeightBound.product hu (fun z => (hw z).difference (hb' z)
    (hf.comp (measurable_const.prodMk measurable_id))
    (hm'.comp (measurable_const.prodMk measurable_id))) (by positivity)).1⟩

/-- Composition with one additional return.
Peel off the outer inverse step and use the same clock
for the two orders of composition. -/
theorem transport_one (U : X × (ℕ → ι) → ℝ → ℝ) (e : ℕ) :
    V.transported (V.transported U 1) e = V.transported U (e+1) := by
  induction e with
  | zero =>
    funext p s
    simp [transported,elapsed]
  | succ e ih =>
    funext p s
    rw [V.transported_succ _ (e+1),V.transported_succ _ e,ih]

/-- Peeling off one discarded profile.
At any earlier depth, write the current transported
difference as the next transport minus the loss. -/
theorem recent_identity (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ)
    (n i e : ℕ) (η t : ℝ) :
    V.transported (V.entryDifference B v n (i+1) η t) e =
      V.transported (V.entryDifference B v n i η t) (e+1) -
      V.transported (V.entryLoss B v n i η t) e := by
  rw [← V.transport_one]
  funext p s
  simp [transported,entryLoss]

/-- Recent step in the pair norm.
The preceding gap enters with coefficient one, so each
discarded profile will be counted exactly once. -/
theorem recent_step (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 < t) (hp : Measurable p) (n i e : ℕ) :
    let W := fun j => V.entryDifference B v n j η t
    productHeight π₀ (pairGap (V.transported (W (i+1)) e) ∘ p) ≤
      productHeight π₀ (pairGap (V.transported (W i) (e+1)) ∘ p) +
      productHeight π₀ (pairGap (V.transported (V.entryLoss B v n i η t) e) ∘ p) := by
  intro W
  have hx := (V.entryDifference_bounds h hv n i η ht).1
  have hy := (V.entryDifference_bounds h hv n (i+1) η ht).1
  have hm : Measurable (uncurry (V.entryLoss B v n i η t)) :=
    (V.measurable_transport hx 1).sub hy
  obtain ⟨hf,hb⟩ := V.transported_gap h hv hc ha he he' ht n i (e+1) hp
  let F := pairGap (V.transported (W i) (e+1)) ∘ p
  let G := pairGap (V.transported (V.entryLoss B v n i η t) e) ∘ p
  have hg : Measurable (uncurry G) := measurable_pairGap (V.measurable_transport hm e) hp
  have hu : uncurry (pairGap (V.transported (W (i+1)) e) ∘ p) = uncurry F - uncurry G := by
    unfold W F G
    rw [V.recent_identity]
    funext z
    simp only [uncurry,comp_apply,pairGap,Pi.sub_apply]
    ring
  rw [productHeight_lp (measurable_pairGap (V.measurable_transport hy e) hp),
    productHeight_lp hf,productHeight_lp hg,hu]
  exact lpNorm_sub_le ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (HeightBound.product hf hb (by positivity)).1) (by norm_num)

/-- Accumulated cost of the recent returns.
The near equality controls every discarded profile in
the chosen block. The price grows only linearly with the
number of recent returns. -/
theorem recent_bound (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k N : ℕ) (he : 0 ≤ η) (he' : η ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hd' : δ < 1/2)
    (hg : Real.exp (H.C*ε.val*N) ≤ 1+δ)
    (hy : (1-δ)*widthEnvelope θ (fun j => V.entryWidth (V.visitMeasure H ε) B v n j η) k ≤
      productHeight (V.visitMeasure H ε) (V.entryDifference B v n (k+N) η t))
    (hp : Measurable p) (hl : 0 ≤ L)
    (hn : ∀ j, π₀.map (pairEndpoint j ∘ p) ≤ ENNReal.ofReal L • V.visitMeasure H ε)
    {start i : ℕ} (hs : k+start ≤ i) (hi : i ≤ k+N) :
    let m := V.visitMeasure H ε
    let A := widthEnvelope θ (fun j => V.entryWidth m B v n j η) k
    let W := fun j => V.entryDifference B v n j η t
    productHeight π₀ (pairGap (W i) ∘ p) ≤
      productHeight π₀ (pairGap (V.transported (W (i-start)) start) ∘ p) +
        start * (2 * Real.sqrt (2*L) * (Real.sqrt (5*δ) * A)) := by
  intro m A W
  let E := 2 * Real.sqrt (2*L) * (Real.sqrt (5*δ) * A)
  let F := fun e => productHeight π₀ (pairGap (V.transported (W (i-e)) e) ∘ p)
  have hA : 0 ≤ A := (V.width_nonneg h H ε hv hc ha n k he he').trans
    (widthEnvelope_self θ (fun j => V.entryWidth m B v n j η) k)
  have hx (e : ℕ) (he₀ : e < start) : F e ≤ F (e+1) + E := by
    let j := i-e-1
    have hj : k+(j-k) = j := by unfold j; omega
    have hj' : j-k < N := by unfold j; omega
    have hw := V.near_loss h H ε hv hc ha n k N he he' ht hd hd' hg hy hj'
    rw [hj] at hw
    obtain ⟨hm,hb⟩ := V.loss_square h H ε hv hc ha n j η ht.1
    have hu := V.plain_gap H ε hp hl hn hm hb e
    have hε := ε.property.1
    have hH := H.upper_pos
    have hge : Real.exp (H.C*ε.val*e) ≤ 2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (show e ≤ N by omega)) (by positivity))).trans (hg.trans (by linarith))
    have hq : L * Real.exp (H.C*ε.val*e) ≤ 2*L := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hge hl
    have hv' := V.recent_step (π₀ := π₀) h hv hc ha he he' ht.1 hp n j e
    rw [show j+1 = i-e by unfold j; omega] at hv'
    unfold F
    rw [show i-(e+1) = j by unfold j; omega]
    exact hv'.trans (add_le_add le_rfl (hu.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num)) hw
      (Real.sqrt_nonneg _) (by positivity))))
  have ht' (e : ℕ) (he₀ : e ≤ start) : F 0 ≤ F e + e*E := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [ih (by omega),hx e he₀]
  have hz : V.transported (W i) 0 = W i := by
    funext z s
    simp [transported,elapsed]
  have hu := ht' start le_rfl
  unfold F at hu
  rw [Nat.sub_zero,hz] at hu
  exact hu

end
end Flows.Framework.YoungStructure.Realization
