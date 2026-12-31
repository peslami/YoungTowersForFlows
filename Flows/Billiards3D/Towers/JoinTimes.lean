import Flows.Billiards3D.Towers.JoinShifted

/-! # The two roof functions in the original coordinates -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {L γ : ℝ} {k : ℕ} (R : Steps S)

/-- The two return times.
The stable time is read at the departing future. The unstable time is read
at the arriving past. Assign one in the absence of a visit. -/
def futureTime (v : A.J) (x : A.I) :=
  if 1 ≤ A.hit R.next (x,v) then
    A.stableGap v (x,v) (A.revisit R.next (x,v)) (A.hit R.next (x,v)) else 1

/-- Past time. -/
def pastTime (u : A.I) (U : ℝ) (y : A.J) :=
  if 1 ≤ A.hit R.prev (u,y) then
    A.unstableGap u U (A.revisit R.prev (u,y)) (u,y) (A.hit R.prev (u,y)) else 1

/-- The stable roof at an arbitrary returning point. -/
theorem futureTime_eq (hT : T.FiniteHorizon) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k) (v : A.J)
    (p : A.I × A.J) (hp : 1 ≤ A.hit R.next p) :
    A.futureTime R v p.1 = A.stableGap v p (A.revisit R.next p) (A.hit R.next p) := by
  obtain ⟨hn,hx⟩ := A.common_future R h₃ p.1 v p.2
  have ht := A.next_return R (p.1,v)
  rw [hn] at ht
  have he : A.revisit R.next (p.1,v) =
      ((A.revisit R.next p).1,(A.revisit R.next (p.1,v)).2) := Prod.ext hx rfl
  rw [futureTime,hn,ite_eq_left hp,he]
  rw [he] at ht
  exact A.stableGap_eq hT h₂ v ht (A.next_return R p)

/-- The unstable roof at an arbitrary point with a previous visit. -/
theorem pastTime_eq (hT : T.FiniteHorizon) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k) (u : A.I) (U : ℝ)
    (p : A.I × A.J) (hp : 1 ≤ A.hit R.prev p) :
    A.pastTime R u U p.2 = A.unstableGap u U (A.revisit R.prev p) p (A.hit R.prev p) := by
  obtain ⟨hn,hy⟩ := A.common_past R h₃ p.2 u p.1
  have ht := A.return_forward R (p := (u,p.2)) (hn.symm ▸ hp)
  rw [hn] at ht
  have he : A.revisit R.prev (u,p.2) =
      ((A.revisit R.prev (u,p.2)).1,(A.revisit R.prev p).2) := Prod.ext rfl hy
  rw [pastTime,hn,ite_eq_left hp,he]
  rw [he] at ht
  exact A.unstableGap_eq hT h₂ u U ht (A.return_forward R hp)

/-- The exact identity in elapsed time. -/
theorem time_identity (hT : T.FiniteHorizon) (h₂ : A.Q2 γ L) (h₃ : A.Spaced k)
    (u : A.I) (v : A.J) (U : ℝ) (p : A.I × A.J) (hp : 1 ≤ A.hit R.prev p) :
    let q := A.revisit R.prev p
    let φ := fun a : A.I × A.J => A.a a.1 v a.2 - (A.b a.2 u a.1 - U)
    A.futureTime R v q.1 = A.pastTime R u U p.2 + φ p - φ q := by
  obtain ⟨hn,hq⟩ := A.revisit_inv R.prev_maps R.next_prev hp
  dsimp only
  rw [A.pastTime_eq R hT h₂ h₃ u U p hp,A.futureTime_eq R hT h₂ h₃ v _
      (show 1 ≤ A.hit R.next (A.revisit R.prev p) by rw [hn]; exact hp),
    hn,hq,stableGap,unstableGap]
  ring

end Flows.Billiards3D.Section.Block
