module

public import Flows.Framework.Cancellation.EarlierGap

/-! # Normalized differences and the loss at a single visit -/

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

/-- Full return average.
The past marginal of the replacement measure applies at
every point, including those outside all boxes. -/
theorem returned_average (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (U : X × (ℕ → ι) → ℝ → ℝ) (z : X × (ℕ → ι)) (s : ℝ) :
    V.partialAverage B (V.transported U 1) z s =
      ∫ y, V.returnedValue U z y s ∂(V.replacePast B z).map Prod.snd := by
  unfold partialAverage stableBox
  rw [V.replacement_mean h]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [stableCoordinates,transported,iterate_one,elapsed,add_zero,returnedValue,returnShift]
  congr 1
  ring

/-- Difference at the next return.
At every fixed point interchange the normalized difference
and the average for almost every height. -/
theorem difference_average (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C)
    (n i : ℕ) (η t : ℝ) (z : X × (ℕ → ι)) :
    V.entryDifference B v n (i+1) η t z =ᵐ[volume]
      V.partialAverage B (V.transported (V.entryDifference B v n i η t) 1) z := by
  let _ : IsFiniteMeasure (V.replacePast B z) :=
    ⟨(V.replacePast_mass h z).trans_lt ENNReal.one_lt_top⟩
  let m := (V.replacePast B z).map Prod.snd
  let F := V.returnedValue (V.entryIterate B v n i) z
  have hi : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun y => F y s) m :=
    V.returned_integrable (V.entryIterate_average h hv n i).1.1
      (fun p => (V.entryIterate_bounds h hv n i p).1) hc z z.1
  have he : V.entryIterate B v n (i+1) =
      V.partialAverage B (V.transported (V.entryIterate B v n i) 1) := by
    rw [entryIterate,iterate_succ_apply']
    rfl
  filter_upwards [hi,(measurePreserving_add_right volume t).quasiMeasurePreserving.ae hi]
    with s hs ht
  rw [V.returned_average h]
  have hw : (fun y => V.returnedValue (V.entryDifference B v n i η t) z y s) =
      fun y => t^(-η) * (F y s - F y (s+t)) := by
    funext y
    simp only [returnedValue,entryDifference,F,add_right_comm s t]
  rw [hw,integral_const_mul,integral_sub hs ht]
  unfold entryDifference
  rw [he,V.returned_average h,V.returned_average h]

/-- Weighted square decomposition.
For a nonnegative future weight, the cross term vanishes
by orthogonality in the stable coordinate. -/
theorem partial_pythagoras (h : Geometry ν μ Z weights D α r B)
    (hm : Measurable (uncurry U)) {w : X → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun z => w z.1.1 * uncurry U z ^ 2) (V.E.m.prod volume)) :
    let G := uncurry (V.partialAverage B U)
    let R := fun z => uncurry U z - G z
    (∫ z, w z.1.1 * uncurry U z ^ 2 ∂V.E.m.prod volume) =
      (∫ z, w z.1.1 * G z ^ 2 ∂V.E.m.prod volume) +
      ∫ z, w z.1.1 * R z ^ 2 ∂V.E.m.prod volume := by
  intro G R
  obtain ⟨hg,hr,hc,he⟩ := V.weighted_orthogonal h hm hw hn hi
  have hx : (∫ z, 2 * (w z.1.1 * G z * R z) ∂V.E.m.prod volume) = 0 := by
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ he
  have ht : (fun z => w z.1.1 * uncurry U z ^ 2) =
      fun z => w z.1.1 * G z ^ 2 + w z.1.1 * R z ^ 2 + 2 * (w z.1.1 * G z * R z) := by
    funext z
    unfold R
    ring
  rw [ht,← integral_add hg hr]
  exact (integral_add (hg.add hr) (hc.const_mul 2)).trans (by
    rw [show (∫ z, 2 * (w z.1.1 * uncurry (V.partialAverage B U) z *
      (uncurry U z - uncurry (V.partialAverage B U) z)) ∂V.E.m.prod volume) = 0 from hx,add_zero]
    rfl)

variable {w : X → ℝ}

/-- Weighted product in height.
The density depends only on the future and can be inserted
before or after adjoining the height coordinate. -/
theorem weighted_height (hw : Measurable w) :
    (V.weightedBase (fun x => ENNReal.ofReal (w x))).prod (volume : Measure ℝ) =
      (V.E.m.prod volume).withDensity (fun z => ENNReal.ofReal (w z.1.1)) := by
  have hm : Measurable (fun p : X × (ℕ → ι) => ENNReal.ofReal (w p.1)) :=
    hw.ennreal_ofReal.comp measurable_fst
  have hd : Measurable (fun z : (X × (ℕ → ι)) × ℝ => ENNReal.ofReal (w z.1.1)) :=
    hm.comp measurable_fst
  ext S hs
  have hi : Measurable (S.indicator (1 : (X × (ℕ → ι)) × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  rw [weightedBase,← lintegral_indicator_one hs,← lintegral_indicator_one (μ :=
    (V.E.m.prod volume).withDensity (fun z => ENNReal.ofReal (w z.1.1))) hs,
    lintegral_withDensity_eq_lintegral_mul _ hd hi,lintegral_prod _ hi.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm hi.lintegral_prod_right',
    lintegral_prod _ (hd.mul hi).aemeasurable]
  apply lintegral_congr
  intro x
  exact (lintegral_const_mul _ (hi.comp (measurable_const.prodMk measurable_id))).symm

/-- Loss in the weighted norm.
The squared norm before averaging splits into the square
of the average and the square of the discarded part. -/
theorem weighted_loss (h : Geometry ν μ Z weights D α r B)
    (hm : Measurable (uncurry U)) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun z => uncurry U z ^ 2)
      ((V.weightedBase (fun x => ENNReal.ofReal (w x))).prod volume)) :
    let m := V.weightedBase (fun x => ENNReal.ofReal (w x))
    productHeight m U ^ 2 = productHeight m (V.partialAverage B U) ^ 2 +
      productHeight m (U - V.partialAverage B U) ^ 2 := by
  intro m
  have hd : Measurable (fun z : (X × (ℕ → ι)) × ℝ => ENNReal.ofReal (w z.1.1)) :=
    hw.ennreal_ofReal.comp (measurable_fst.comp measurable_fst)
  have ht : ∀ᵐ z ∂V.E.m.prod (volume : Measure ℝ), ENNReal.ofReal (w z.1.1) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [V.weighted_height hw,integrable_withDensity_iff_integrable_smul' hd ht] at hi
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hi
  have he (F : X × (ℕ → ι) → ℝ → ℝ) : productHeight m F ^ 2 =
      ∫ z, w z.1.1 * uncurry F z ^ 2 ∂V.E.m.prod volume := by
    unfold m productHeight
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),V.weighted_height hw,
      integral_withDensity_eq_integral_toReal_smul hd ht]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  rw [he,he,he]
  exact V.partial_pythagoras h hm hw hn hi

/-- Weight after one inverse return.
Translation invariance eliminates the return time. The
remaining change of variables composes the density with
the future map. -/
theorem transported_height (hm : Measurable (uncurry U)) (hb : ∀ p, HeightBound (U p) K)
    (hk : 0 ≤ K) {d : X → ℝ≥0∞} (hd : Measurable d) [IsFiniteMeasure (V.weightedBase d)] :
    productHeight (V.weightedBase d) (V.transported U 1) =
      productHeight (V.weightedBase (d ∘ T.F)) U := by
  let m := V.weightedBase d
  have hp := V.E.inverse_preserves.measurable
  have ht (z) : HeightBound (V.transported U 1 z) K :=
    (hb ((backward T.B)^[1] z)).translated (a := -elapsed tail V.previousTime 1 z.2)
      (Eventually.of_forall fun s => by simp [transported])
  have hi := (HeightBound.product (m := m) (V.measurable_transport hm 1) ht hk).1
  have hj := (HeightBound.product (m := m.map (backward T.B)) hm hb hk).1
  rw [← V.weightedBase_backward hd,productHeight,productHeight,
    integral_prod _ hi,integral_prod _ hj,
    integral_map hp.aemeasurable hj.integral_prod_left.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  exact integral_add_right_eq_self (fun s => U (backward T.B p) s ^ 2)
    (elapsed tail V.previousTime 1 p.2)

omit [MetricSpace X] in
/-- Height norm under sectionwise equality.
Each fixed base point may have its own exceptional heights. -/
theorem height_congr {m : Measure (X × (ℕ → ι))}
    (hu : Measurable (uncurry U)) (hw : Measurable (uncurry W))
    (he : ∀ z, U z =ᵐ[volume] W z) : productHeight m U = productHeight m W := by
  have ht : uncurry U =ᵐ[m.prod volume] uncurry W :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu hw)).mpr
      (Eventually.of_forall he)
  exact congrArg Real.sqrt (integral_congr_ae (ht.mono fun _ hx => congrArg (· ^ 2) hx))

/-- Discarded profile.
Subtract the next normalized difference from the transported
one, with the index referring to the profile before the step. -/
def entryLoss (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ) (n i : ℕ) (η t : ℝ) :=
  V.transported (V.entryDifference B v n i η t) 1 - V.entryDifference B v n (i+1) η t

/-- One-step loss identity.
Express the three terms in the weighted base measures.
The density on the incoming side contains the future map. -/
theorem entry_loss (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n i : ℕ) (η : ℝ) (ht : 0 < t) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    [IsFiniteMeasure (V.weightedBase (fun x => ENNReal.ofReal (w x)))] :
    let d := fun x => ENNReal.ofReal (w x)
    let m := V.weightedBase d
    productHeight (V.weightedBase (d ∘ T.F)) (V.entryDifference B v n i η t) ^ 2 =
      productHeight m (V.entryDifference B v n (i+1) η t) ^ 2 +
        productHeight m (V.entryLoss B v n i η t) ^ 2 := by
  intro d m
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n i η ht
  have he := (V.entryDifference_bounds h hv n (i+1) η ht).1
  have hd : Measurable d := hw.ennreal_ofReal
  rw [← V.transported_height hm hb (by positivity) hd]
  let F := V.transported (V.entryDifference B v n i η t) 1
  have hf := V.measurable_transport hm 1
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hi (μ : Measure (X × (ℕ → ι))) [IsFiniteMeasure μ] :=
    (HeightBound.product (m := μ) hf (fun z =>
      (hb ((backward T.B)^[1] z)).translated (a := -elapsed tail V.previousTime 1 z.2)
        (Eventually.of_forall fun s => by simp [transported])) (by positivity)).1
  have hg : Measurable (uncurry (V.partialAverage B F)) :=
    (V.partial_preserves h F ⟨hf,hi V.E.m⟩).1.1
  have hx := V.difference_average h hv hc n i η t
  have hz := V.weighted_loss h hf hw hn (hi m)
  have hs : productHeight m (V.entryLoss B v n i η t) =
      productHeight m (F - V.partialAverage B F) :=
    height_congr (U := V.entryLoss B v n i η t) (W := F - V.partialAverage B F)
      (hf.sub he) (hf.sub hg) (fun z => (hx z).mono fun s heq => congrArg (F z s - ·) heq)
  rw [height_congr (m := m) he hg hx,hs]
  exact hz

/-- Iterated weighted losses.
Count the discarded profiles starting at index zero. The
weight for each discarded profile includes precisely the
future iterates following that step. -/
theorem entry_losses (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k i : ℕ) (η : ℝ) (ht : 0 < t) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    [IsFiniteMeasure (V.weightedBase (fun x => ENNReal.ofReal (w x)))] :
    let m := fun j => V.weightedBase ((fun x => ENNReal.ofReal (w x)) ∘ T.F^[j])
    productHeight (m i) (V.entryDifference B v n k η t) ^ 2 =
      productHeight (m 0) (V.entryDifference B v n (k+i) η t) ^ 2 +
      ∑ e ∈ Finset.range i,
        productHeight (m (i-e-1)) (V.entryLoss B v n (k+e) η t) ^ 2 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    intro m
    let d := fun x => ENNReal.ofReal (w x)
    have hd : Measurable d := hw.ennreal_ofReal
    let _ : IsFiniteMeasure (V.weightedBase (fun x => ENNReal.ofReal ((w ∘ T.F) x))) := by
      change IsFiniteMeasure (V.weightedBase (d ∘ T.F))
      rw [← V.weightedBase_backward hd]
      infer_instance
    specialize ih (hw.comp T.strips.invariant.measurable) (fun x => hn _)
    have he (j : ℕ) : V.weightedBase ((fun x => ENNReal.ofReal ((w ∘ T.F) x)) ∘ T.F^[j]) =
        m (j+1) := by
      unfold m
      rw [iterate_succ']
      rfl
    dsimp only at ih
    simp only [he] at ih
    rw [ih,Finset.sum_range_succ,show i+1-i-1 = 0 by omega]
    have hx := V.entry_loss h hv hc ha n (k+i) η ht hw hn
    change productHeight (m 1) _ ^ 2 = productHeight (m 0) _ ^ 2 +
      productHeight (m 0) _ ^ 2 at hx
    rw [hx,Nat.add_succ,add_assoc,add_comm (productHeight (m 0) (V.entryLoss B v n (k+i) η t)^2)]
    congr 2
    apply Finset.sum_congr rfl
    intro e he'
    have hu := Finset.mem_range.mp he'
    rw [show i-e-1+1 = i+1-e-1 by omega]

end
end Flows.Framework.YoungStructure.Realization
