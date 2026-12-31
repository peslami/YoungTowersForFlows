module

public import Flows.Framework.Towers.WordCover
public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement

/-! # The first cylinder below a prescribed diameter -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

namespace Cylinders
variable {r lam : ℝ} {width : List ι → ℝ}

/-- Cylinder sizes.
List order places the most recent departure first.
Extending the itinerary therefore puts a symbol on the left. -/
structure Sizes (width : List ι → ℝ) (lam : ℝ) : Prop where
  unit : width [] = 1
  positive : ∀ w, 0 < width w
  lower : 0 < lam
  upper : lam < 1
  shrink : ∀ i w, width (i :: w) ≤ lam * width w

/-- Itinerary at a future.
At each length require a unique word at this point.
No choice of a word on the exceptional set is required. -/
structure Track (T : YoungStructure ψ X Y ι) (x : X) (p : ℕ → List ι) : Prop where
  length : ∀ n, (p n).length = n
  member : ∀ n, x ∈ wordStrip T.F T.A (p n)
  unique : ∀ w, x ∈ wordStrip T.F T.A w → w = p w.length

/-- Full set of itineraries.
Use the same full set at all return depths. -/
theorem tracks (T : YoungStructure ψ X Y ι) : ∀ᵐ x ∂T.ν, ∃ p, Track T x p := by
  let _ := T.countable
  filter_upwards [T.strips.word_unique,ae_all_iff.mpr fun n => T.strips.block_cover n] with x hx h
  have he (n) := (word_domain T.F T.A n x).mpr ((block_domain T.F T.A n x).mp (h n))
  choose p hl hm using he
  exact ⟨p,hl,hm,fun w hw => hx w (p w.length) (hl _).symm hw (hm _)⟩

variable {x : X} {p : ℕ → List ι}

/-- Successive cylinders.
The new symbol records the next departure. -/
theorem Track.step (h : Track T x p) (n : ℕ) : ∃ i, p (n+1) = i :: p n := by
  have hl := h.length (n+1)
  have hx := h.member (n+1)
  cases he : p (n+1) with
  | nil => simp [he] at hl
  | cons i w =>
    rw [he] at hx hl
    have hw := h.unique w hx.2
    rw [Nat.succ.inj hl] at hw
    exact ⟨i,congrArg (List.cons i) hw⟩

/-- Geometric decrease along a track.
The initial index may be chosen after fixing the future. -/
theorem Track.decrease (h : Track T x p) (hs : Sizes width lam) (n k : ℕ) :
    width (p (n+k)) ≤ lam^k * width (p n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i,hi⟩ := h.step (n+k)
    rw [← Nat.add_assoc,hi,pow_succ',mul_assoc]
    exact (hs.shrink _ _).trans (mul_le_mul_of_nonneg_left ih hs.lower.le)

/-- Last cylinder above the cutoff.
The next diameter is strictly below the cutoff. Equality
at the current cylinder is allowed. -/
def exitSet (T : YoungStructure ψ X Y ι) (width : List ι → ℝ) (r : ℝ) (w : List ι) :=
  {x ∈ wordStrip T.F T.A w | r ≤ width w ∧
    ∃ i, x ∈ wordStrip T.F T.A (i :: w) ∧ width (i :: w) < r}

/-- Measurable stopping sets.
Only countably many comparisons of numerical diameters enter. -/
theorem exit_measurable (T : YoungStructure ψ X Y ι) (width : List ι → ℝ)
    (r : ℝ) (w : List ι) : MeasurableSet (exitSet T width r w) := by
  let _ := T.countable
  unfold exitSet
  simp only [ofPred_and,ofPred_exists]
  exact (T.strips.word_set w).inter ((measurableSet_setOfPred.mpr measurable_const).inter
    (MeasurableSet.iUnion fun i => (T.strips.word_set _).inter (measurableSet_setOfPred.mpr measurable_const)))

/-- Existence of the last cylinder.
The empty word has diameter one and the diameters tend to zero. -/
theorem Track.exit (h : Track T x p) (hs : Sizes width lam) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ n, x ∈ exitSet T width r (p n) := by
  classical
  have hz : width (p 0) = 1 := by rw [List.eq_nil_of_length_eq_zero (h.length 0),hs.unit]
  have he : ∃ n, width (p n) < r := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr hs.upper
    have hb := h.decrease hs 0 k
    rw [hz,mul_one,zero_add] at hb
    exact ⟨k,hb.trans_lt hk⟩
  have hn := Nat.find_spec he
  cases hN : Nat.find he with
  | zero => rw [hN,hz] at hn; exact (not_lt.mpr hu hn).elim
  | succ n =>
    obtain ⟨i,hi⟩ := h.step n
    rw [hN,hi] at hn
    exact ⟨n,h.member n,le_of_not_gt (Nat.find_min he (by rw [hN]; omega)),
      i,hi ▸ h.member (n+1),hn⟩

/-- Decreasing diameters.
Every later cylinder is at most as large as the earlier one. -/
theorem Track.antitone (h : Track T x p) (hs : Sizes width lam) :
    Antitone (fun n => width (p n)) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨i,hi⟩ := h.step n
  rw [hi]
  exact (hs.shrink _ _).trans (mul_le_of_le_one_left (hs.positive _).le hs.upper.le)

/-- Cutoff index.
Any other cylinder of diameter at least the cutoff on
this track occurs no later than the stopping cylinder. -/
theorem Track.before (h : Track T x p) (hs : Sizes width lam)
    {n : ℕ} (hn : x ∈ exitSet T width r (p n)) {w : List ι}
    (hx : x ∈ wordStrip T.F T.A w) (hw : r ≤ width w) : w.length ≤ n := by
  obtain ⟨i,hi,hb⟩ := hn.2.2
  have hu := h.unique _ hi
  rw [List.length_cons,h.length] at hu
  rw [hu] at hb
  by_contra! he
  exact hb.not_ge (hw.trans ((congrArg width (h.unique w hx)).le.trans (h.antitone hs he)))

/-- Uniqueness of the stopping cylinder.
All stopping sets are disjoint on the full set of tracks. -/
theorem Track.unique_exit (h : Track T x p) (hs : Sizes width lam)
    {w v : List ι} (hw : x ∈ exitSet T width r w) (hv : x ∈ exitSet T width r v) :
    w = v := by
  have h₁ := h.unique w hw.1
  have h₂ := h.unique v hv.1
  have hl : w.length = v.length := le_antisymm
    (h.before hs (h₂ ▸ hv) hw.1 hw.2.1) (h.before hs (h₁ ▸ hw) hv.1 hv.2.1)
  exact h₁.trans ((congrArg p hl).trans h₂.symm)

end Cylinders
end
end Flows.Framework
