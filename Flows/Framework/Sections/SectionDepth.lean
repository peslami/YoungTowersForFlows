module

public import Flows.Framework.Sections.SectionCoordinates

/-! # Separation times and contraction through a section word -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

/-- Change of section origin. Use the regular
invertible return map and reindex all finite agreement intervals. -/
def Reindexes (A : SectionAgreement S) (f : S → S) : Prop :=
  ∀ (n : ℕ) (i j : ℤ), i ≤ j → ∀ p q,
    A.agree i j (f^[n] p) (f^[n] q) ↔ A.agree (i+n) (j+n) p q

namespace Product
variable (D : A.Product X Y) {lam : ℝ} (hl : 0 < lam)

/-- Last common future index. The index is uniform
in the fixed past and equals the exponent of the separation distance. -/
theorem future_depth {x z : X} (hne : x ≠ z) :
    let _ := D.futureMetric hl
    ∃ n : ℕ, dist x z = exp (-lam*n) ∧ ∀ y (m : ℕ),
      A.agree 0 m (D.point (x,y)) (D.point (z,y)) ↔ m ≤ n := by
  let _ := D.futureMetric hl
  let n := PiNat.firstDiff (D.future x) (D.future z)
  have h := D.injective.1.ne hne
  refine ⟨n,?_,?_⟩
  · change separation D.future (exp (-lam)) x z = _
    rw [separation,ite_eq_right h,mul_comm (-lam),Real.exp_nat_mul]
  intro y m
  have he (k : ℕ) : A.agree 0 (k+1) (D.point (x,y)) (D.point (z,y)) ↔
      D.future x k = D.future z k := by
    rw [← A.future_eq,(Prod.mk.inj (D.pair x y)).1,(Prod.mk.inj (D.pair z y)).1]
  constructor
  · intro ha
    by_contra! hn
    exact PiNat.apply_firstDiff_ne h ((he n).mp (A.mono ha le_rfl (by omega) (by omega)))
  intro hm
  cases m with
  | zero => simpa using D.backward y x z 0
  | succ m =>
    rw [Nat.cast_succ,he]
    exact PiNat.apply_eq_of_lt_firstDiff (show m < n by omega)

/-- Last common past index. Fix the future coordinate. -/
theorem past_depth {y v : Y} (hne : y ≠ v) :
    let _ := D.pastMetric hl
    ∃ n : ℕ, dist y v = exp (-lam*n) ∧ ∀ x (m : ℕ),
      A.agree (-m) 0 (D.point (x,y)) (D.point (x,v)) ↔ m ≤ n := by
  let _ := D.pastMetric hl
  let n := PiNat.firstDiff (D.past y) (D.past v)
  have h := D.injective.2.ne hne
  refine ⟨n,?_,?_⟩
  · change separation D.past (exp (-lam)) y v = _
    rw [separation,ite_eq_right h,mul_comm (-lam),Real.exp_nat_mul]
  intro x m
  have he (k : ℕ) : A.agree (-(k+1:ℤ)) 0 (D.point (x,y)) (D.point (x,v)) ↔
      D.past y k = D.past v k := by
    rw [← A.past_eq,(Prod.mk.inj (D.pair x y)).2,(Prod.mk.inj (D.pair x v)).2]
  constructor
  · intro ha
    by_contra! hn
    exact PiNat.apply_firstDiff_ne h ((he n).mp (A.mono ha (by omega) (by omega) le_rfl))
  intro hm
  cases m with
  | zero => simpa using D.forward x y v 0
  | succ m =>
    rw [Nat.cast_succ,he]
    exact PiNat.apply_eq_of_lt_firstDiff (show m < n by omega)

variable {f : S → S}

/-- Inverse contraction. When the two departures and
two arrivals have respective common past coordinates, the return adds
the entire word length to the common future. -/
theorem inverse_contract (hf : Injective f) (hr : A.Reindexes f)
    {x z u w : X} {y v : Y} {n : ℕ}
    (hp : f^[n] (D.point (x,y)) = D.point (u,v))
    (hq : f^[n] (D.point (z,y)) = D.point (w,v)) :
    let _ := D.futureMetric hl
    dist x z ≤ exp (-lam*n) * dist u w := by
  intro metricX
  by_cases h : x = z
  · rw [h,dist_self]; positivity
  have hu : u ≠ w := by
    intro he
    rw [he] at hp
    exact h (Prod.mk.inj (D.inj ((hf.iterate n) (hp.trans hq.symm)))).1
  obtain ⟨m,hm,hh⟩ := D.future_depth hl hu
  have he := A.glue (by omega) (by omega) (D.backward v u w n) ((hh v m).mpr le_rfl)
  rw [← hp,← hq,hr n _ _ (by omega),neg_add_cancel,← Nat.cast_add] at he
  obtain ⟨k,hk,he'⟩ := D.future_depth hl h
  have hk' := (he' y _).mp he
  rw [hk,hm,← exp_add,exp_le_exp]
  have hb : (m:ℝ)+n ≤ k := by exact_mod_cast hk'
  nlinarith

/-- Forward contraction. The same word adds its length
to the agreement in the past at the image. -/
theorem forward_contract (hr : A.Reindexes f)
    {x u : X} {y v y' v' : Y} {n : ℕ}
    (hp : f^[n] (D.point (x,y)) = D.point (u,y'))
    (hq : f^[n] (D.point (x,v)) = D.point (u,v')) :
    let _ := D.pastMetric hl
    dist y' v' ≤ exp (-lam*n) * dist y v := by
  intro metricY
  by_cases h : y' = v'
  · rw [h,dist_self]; positivity
  have hu : y ≠ v := by
    intro he
    rw [he] at hp
    exact h (Prod.mk.inj (D.inj (hp.symm.trans hq))).2
  obtain ⟨m,hm,hh⟩ := D.past_depth hl hu
  have he := A.glue (by omega) (by omega) ((hh x m).mpr le_rfl) (D.forward x y v n)
  obtain ⟨k,hk,he'⟩ := D.past_depth hl h
  have hk' : m+n ≤ k := by
    rw [← he' u _,← hp,← hq,hr n _ _ (by omega),zero_add,Nat.cast_add,
      show -((m:ℤ)+n)+n = -m by ring]
    exact he
  rw [hk,hm,← exp_add,exp_le_exp]
  have hb : (m:ℝ)+n ≤ k := by exact_mod_cast hk'
  nlinarith

end Product
end SectionAgreement
end Flows.Framework
