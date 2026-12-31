module

public import Flows.Anosov.Records.RecordsJump
public import Flows.Anosov.Records.RecordsScaleSum

/-! # Stopping estimates from the nested scale comparison -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q D : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ} (P : ArcPartitions I f l)
    {h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ} {d x : ℝ} {m n K : ℕ} {Z : Set ℝ}
    {L C A c : ℝ}

/-- Comparison on eligible records.
Use both exponential inequalities with the actual block duration. -/
def Bounds (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ) (Z : Set ℝ) (K : ℕ)
    (L C A c : ℝ) :=
  ∀ m n : ℕ, m ≤ n → ∀ Q ∈ (P.atBlock m).cells, Record h m Q.labels →
    (Q.labels ∩ Z).Nonempty → ∀ D ∈ (P.atBlock n).cells, D.labels ⊆ Q.labels →
      L * exp (-(C * ↑(K*n-K*m : ℕ))) * s m Q ≤ s n D ∧
      s n D ≤ A * exp (-(c * ↑(K*n-K*m : ℕ))) * s m Q

variable {P}

/-- Scale at the stop.
Apply the threshold inequality on each preceding set. -/
theorem Bounds.at_cut (hb : P.Bounds h s Z K L C A c)
    (hq : Q ∈ (P.atBlock m).cells) (hx : x ∈ P.earlier h s d Z m Q) :
    L * exp (-(C * K * delay h P.cell m x)) * s m Q ≤ P.cutScale h s d x ∧
    P.cutScale h s d x ≤ d := by
  obtain ⟨⟨hz,hx⟩,n,hn⟩ := hx
  rw [hn.1.scale]
  refine ⟨?_,hn.1.1.2⟩
  have hr := hn.2.2.1
  rw [cell,(P.atBlock m).containing_eq hq hx] at hr
  obtain ⟨hd,hy⟩ := (P.atBlock n).contains ((P.atBlock m).sub _ hq hx)
  have H := (hb _ _ hn.2.1.le Q hq hr ⟨x,hx,hz⟩ _ hd (P.nested hn.2.1.le hq hd hx hy)).1
  have he : K*n-K*m = K*delay h P.cell m x := by
    rw [← hn.wait.1,Nat.mul_add,Nat.add_sub_cancel_left]
  rwa [he,Nat.cast_mul,← mul_assoc C] at H

/-- Existence almost everywhere.
Use recurrence and positivity of the initial scale. -/
theorem Bounds.stops {ν : Measure ℝ} (hb : P.Bounds h s Z K L C A c)
    (hd : 0 < d) (hi : d < s 0 I) (hc : 0 < c) (hK : 0 < K)
    (hh : ∀ n, ∀ Q ∈ (P.atBlock n).cells, Record h n Q.labels →
      ∀ᵐ x ∂ν, x ∈ Q.labels → ∃ k, Hit h P.cell n x k) :
    ∀ᵐ x ∂ν, x ∈ I.labels → x ∈ Z → ∃ m n, P.Precedes h s d m n x := by
  filter_upwards [P.recurrent hh] with x hx hx' hz
  have hi' : I ∈ (P.atBlock 0).cells := by rw [P.start]; exact rfl
  have hr := P.first_record (h := h) hx'
  rw [cell,(P.atBlock 0).containing_eq hi' hx'] at hr
  obtain ⟨n,hn⟩ := P.crossing (s := s) (A := A) (W := s 0 I) hd
    (mul_pos hc (Nat.cast_pos.mpr hK)) (hx hx') (by
      intro n _
      have hm := (P.atBlock n).contains hx'
      have H := (hb 0 n (Nat.zero_le _) I hi' hr ⟨x,hx',hz⟩ _
        hm.1 ((P.atBlock n).sub _ hm.1)).2
      simpa only [Nat.mul_zero,Nat.sub_zero,Nat.cast_mul,mul_assoc] using H)
  obtain ⟨m,hm⟩ := First.preceding hn hx' hi
  exact ⟨m,n,hm⟩

/-- Jump estimate.
Normalize the preceding cell and apply exponential integrability. -/
theorem Bounds.jump {B b : ℝ} (hb : P.Bounds h s Z K L C A c)
    (hl : 0 < L) (hC : 0 < C) (hK : 0 < K) (hB : 0 ≤ B) (hb' : 0 < b)
    (hz : MeasurableSet Z) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ R : ℝ, ∀ d > 0, ∀ m, ∀ Q ∈ (P.atBlock m).cells, 0 < s m Q →
      ∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ], μ.real univ ≤ 1 →
      (∀ j : ℕ, μ.real {x | j < delay h P.cell m x} ≤ B * exp (-(b*↑(K*j:ℕ)))) →
        let E := P.earlier h s d Z m Q
        let w := fun x => (d/P.cutScale h s d x)^κ
        IntegrableOn w E μ ∧ μ.real E ≤ (∫ x in E, w x ∂μ) ∧
          (∫ x in E, w x ∂μ) ≤ R * (d/s m Q)^κ := by
  let κ := b/(2*C)
  have hk : 0 < κ := by unfold κ; positivity
  have hr : C * K * κ < b * K := by
    have h : C * κ < b := by unfold κ; field_simp; linarith
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr hK)
  refine ⟨κ,hk,L⁻¹ ^ κ * momentBound B (b*K) (C*K*κ),?_⟩
  intro d hd m Q hq hQ μ _ hu ht
  exact jump_integral hu hB (τ := delay h P.cell m)
    (fun j => by simpa only [Nat.cast_mul,mul_assoc] using ht j)
    (P.delay_measurable h m) hk hr hl hQ hd (P.earlier_measurable hz)
    P.cutScale_measurable (fun _ hx => hb.at_cut hq hx)

/-- Admissibility.
Exclude all earlier records below the threshold. -/
def Admissible (P : ArcPartitions I f l) (h : ℕ → ℝ → ℝ)
    (s : ℕ → ArcCell → ℝ) (d : ℝ) (Z : Set ℝ) (m : ℕ) (Q : ArcCell) :=
  Q ∈ (P.atBlock m).cells ∧ Record h m Q.labels ∧ (Q.labels ∩ Z).Nonempty ∧
    ∀ x ∈ Q.labels, ∀ i ≤ m, Record h i (P.cell i x) → d < s i ((P.atBlock i).containing x)

/-- Admissibility from assignment.
Use the common history of the assigned cell. -/
theorem of_earlier (hq : Q ∈ (P.atBlock m).cells) (hx : x ∈ P.earlier h s d Z m Q) :
    P.Admissible h s d Z m Q := by
  obtain ⟨⟨hz,hx⟩,n,hn⟩ := hx
  have hr := hn.2.2.1
  rw [cell,(P.atBlock m).containing_eq hq hx] at hr
  refine ⟨hq,hr,⟨x,hx,hz⟩,?_⟩
  intro y hy i hi
  rw [cell,P.history hi hq hx y hy]
  exact hn.wait.2 i hi

/-- Eligible times.
Retain the scales above the specified fraction of the threshold. -/
def times (P : ArcPartitions I f l) (h : ℕ → ℝ → ℝ)
    (s : ℕ → ArcCell → ℝ) (d : ℝ) (Z : Set ℝ) (a x : ℝ) : Set ℕ :=
  {m | let Q := (P.atBlock m).containing x
       x ∈ Q.labels ∧ P.Admissible h s d Z m Q ∧ a*d ≤ s m Q}

/-- Sum over eligible times.
Count each elapsed block time once. -/
theorem Bounds.sum (hb : P.Bounds h s Z K L C A c)
    (hA : 0 < A) (hc : 0 < c) (hK : 0 < K) {a θ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < θ) (x : ℝ) :
    let g := fun i : P.times h s d Z a x => (d/s i.val ((P.atBlock i.val).containing x))^θ
    Summable g ∧ ∑' i, g i ≤ scaleBound A c θ * a^(-θ) := by
  apply scale_sum (t := fun i : P.times h s d Z a x => K*i.val)
    (s := fun i => s i.val ((P.atBlock i.val).containing x))
    (fun i j e => Subtype.ext (Nat.eq_of_mul_eq_mul_left hK e))
    hA hc ha hd ht (fun i => i.property.2.2)
  intro i j hij
  have H := Nat.le_of_mul_le_mul_left hij hK
  have hi := i.property.2.1
  have hj := j.property.2.1
  exact (hb _ _ H _ hi.1 hi.2.1 hi.2.2.1 _ hj.1
    (P.nested H hi.1 hj.1 i.property.1 j.property.1)).2

end Flows.Anosov.Records.ArcPartitions
