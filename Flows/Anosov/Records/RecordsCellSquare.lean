module

public import Flows.Anosov.Records.RecordsCircuit

/-! # Squared displacement on a parent record -/

@[expose] public section
open Real Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l d x : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {m K : ℕ} {Z : Set ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ArcPartitions I f l}

/-- Selected scale.
Read the stopping scale on each selected interval. -/
theorem selected_scale (i : F.selected h s d Z Q) (hx : x ∈ i.val.2.labels) :
    F.cutScale h s d x = s i.val.1 i.val.2 ∧ s i.val.1 i.val.2 ≤ d := by
  have hf := selected_first i hx
  have hw := hf.1.2
  rw [hf.scale,(F.atBlock i.val.1).containing_eq i.property.1 hx]
  rw [(F.atBlock i.val.1).containing_eq i.property.1 hx] at hw
  exact ⟨rfl,hw⟩

/-- Square on the selected family.
Combine the raw jump bound and the component estimate. -/
theorem Bounds.squared {L C A c B b : ℝ} (hb : F.Bounds h s Z K L C A c)
    (hl : 0 < L) (hC : 0 < C) (hA : 0 < A) (hc : 0 < c)
    (hK : 0 < K) (hB : 0 ≤ B) (hb' : 0 < b) (hz : MeasurableSet Z)
    (hs₀ : ∀ n Q, 0 ≤ s n Q) (hpos : ∀ n, ∀ D ∈ (F.atBlock n).cells, 0 < s n D)
    (hv : ∀ n, ∀ D ∈ (F.atBlock n).cells, 0 < ν D.labels)
    (htail : ∀ n, ∀ D ∈ (F.atBlock n).cells, Record h n D.labels →
      let μ := (ν D.labels)⁻¹ • ν.restrict D.labels
      ∀ j : ℕ, μ.real {x | j < delay h F.cell n x} ≤ B * exp (-(b*↑(K*j:ℕ)))) :
    ∃ κ R : ℝ, 0 < κ ∧ 0 < R ∧
      ∀ d > 0, ∀ m Q (hq : F.Admissible h s d Z m Q) (hp : 0 < ν (Q.labels ∩ Z))
      (hs : ∀ᵐ x ∂ν, x ∈ I.labels → x ∈ Z → ∃ j n, F.Precedes h s d j n x),
      let D := stopping hq hz hp hv hs
      ν.real Q.labels ≤ 2*ν.real D.Y →
      ∀ (M a : ℝ), 0 < a → ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      ∀ τ : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ,
      Integrable (fun p => τ p ^ 2) ((D.triples M).prod (η.prod η)) →
      (∀ i : F.selected h s d Z Q,
        a * (s i.val.1 i.val.2)^2 ≤ ∫ p, τ p ^ 2 ∂D.component M η i) →
      a * (2*R*(1 + scaleBound A c κ))^(-(2/κ)) * d^2 ≤
        ∫ p, τ p ^ 2 ∂(D.triples M).prod (η.prod η) := by
  obtain ⟨κ,R,hk,hR,hr⟩ := hb.raw_jump hl hC hK hB hb' hz
  refine ⟨κ,R,hk,hR,?_⟩
  intro d hd m Q hq hp hs D hmass M a ha η _ τ ht hlocal
  have hj (i : F.parents h s d Z m Q) :=
    hr d hd _ _ i.property.1 ν (hv _ _ i.property.1.1)
      (htail _ _ i.property.1.1 i.property.1.2.1)
  refine D.record_square M hd hk hA hc hR ha
    (Q := fun i : F.parents h s d Z m Q => i.val.2.labels)
    (E := fun i => F.earlier h s d Z i.val.1 i.val.2)
    (s := fun i => s i.val.1 i.val.2)
    (t := fun i => K*i.val.1)
    (w := fun i => s i.val.1 i.val.2)
    (f := fun x => (d/F.cutScale h s d x)^κ)
    measurableSet_Ico (fun _ => measurableSet_Ico)
    (fun i => i.property.2.2) (fun _ => parents_injective hK)
    (fun i => i.property.1.above.le) (fun _ => hb.parents_le hK)
    (fun _ => F.earlier_measurable hz) (fun _ _ h => (parents_disjoint h).aedisjoint)
    (parents_cover hq hs) hmass ?_ ?_ (fun i => (hj i).1) (fun i => (hj i).2) ?_ ht hlocal
  · intro i
    have hx : i.val.2.left ∈ i.val.2.labels := ⟨le_rfl,i.val.2.lt⟩
    exact ⟨hpos _ _ i.property.1,(selected_scale i hx).2⟩
  · intro x
    exact Real.rpow_nonneg (div_nonneg hd.le (hs₀ _ _)) _
  intro i
  have hm : MeasurableSet (D.piece i ∩ D.Y) := (D.sets i).inter D.measurable
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [(selected_scale i hx.1).1]

end Flows.Anosov.Records.ArcPartitions
