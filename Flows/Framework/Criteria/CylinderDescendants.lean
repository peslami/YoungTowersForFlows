module

public import Flows.Framework.Criteria.CylinderTail
public import Flows.Framework.Criteria.SingleBox

/-! # Descendant cylinders at a comparable scale -/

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

variable {x : X} {p : ℕ → List ι} {κ t : ℝ}
variable {d : X → X → ℝ} {C c η K : ℝ} {m : Measure Y}
variable {E L : ℝ}
open scoped Classical

/-- Eligible descendant.
Require containment of the entire cylinder. The lower
diameter bound allows equality at the prescribed scale. -/
def Eligible (T : YoungStructure ψ X Y ι) (width : List ι → ℝ) (r : ℝ) (w v : List ι) : Prop :=
  wordStrip T.F T.A v ⊆ wordStrip T.F T.A w ∧ r ≤ width v

/-- Nesting on a track.
Removing the latest departure enlarges the cylinder. -/
theorem Track.nested (h : Track T x p) {i n : ℕ} (hi : i ≤ n) :
    wordStrip T.F T.A (p n) ⊆ wordStrip T.F T.A (p i) := by
  induction n, hi using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih =>
    obtain ⟨j,he⟩ := h.step n
    rw [he]
    exact inter_subset_right.trans ih

/-- Coverage inside the initial cylinder.
Every future with a track in the initial cylinder stops
in an eligible descendant, possibly the initial one. -/
theorem exit_cover (T : YoungStructure ψ X Y ι) (hs : Sizes width lam)
    (hr : 0 < r) (hu : r ≤ 1) {w : List ι} (hw : r ≤ width w) :
    T.ν (wordStrip T.F T.A w) ≤ ∑' v, if Eligible T width r w v then
      T.ν (exitSet T width r v) else 0 := by
  let _ := T.countable
  let U := fun v => if Eligible T width r w v then exitSet T width r v else ∅
  have hh : wordStrip T.F T.A w ≤ᵐ[T.ν] ⋃ v, U v := by
    filter_upwards [tracks T] with x hx
    intro hw'
    obtain ⟨p,h⟩ := hx
    obtain ⟨n,hn⟩ := h.exit hs hr hu
    have he : Eligible T width r w (p n) := by
      refine ⟨?_,hn.2.1⟩
      exact (h.nested (h.before hs hn hw' hw)).trans
        (show wordStrip T.F T.A (p w.length) ⊆ wordStrip T.F T.A w by
          rw [← h.unique w hw'])
    exact mem_iUnion.mpr ⟨p n,by simpa only [U,ite_eq_left he] using hn⟩
  refine (measure_mono_ae hh).trans ((measure_iUnion_le U).trans_eq ?_)
  exact tsum_congr fun v => by by_cases h : Eligible T width r w v <;> simp [U,h]

/-- Weighted sum over descendants.
Restrict the geometric sum to the initial cylinder.
The endpoint set can then be inserted without changing
the bound on the geometric factor. -/
theorem descendant_sum (T : YoungStructure ψ X Y ι) (hs : Sizes width lam)
    (hr : 0 < r) (ht : 0 < t) (hk : 0 < κ) (w : List ι) (A : Set X)
    (P : List ι → Prop) (hp : ∀ v, P v →
      wordStrip T.F T.A v ⊆ wordStrip T.F T.A w ∧ t*r ≤ width v) :
    (∑' v, if P v then ENNReal.ofReal ((r/width v)^κ) *
      T.ν (A ∩ wordStrip T.F T.A v) else 0) ≤
      ENNReal.ofReal ((1-lam^κ)⁻¹ * t^(-κ)) * T.ν (A ∩ wordStrip T.F T.A w) := by
  let a := fun v => if P v then ENNReal.ofReal ((r/width v)^κ) else 0
  have ha (v) (hv : a v ≠ 0) : t*r ≤ width v ∧ a v ≤ ENNReal.ofReal ((r/width v)^κ) := by
    by_cases h : P v
    · exact ⟨(hp v h).2,by simp [a,h]⟩
    simp [a,h] at hv
  refine le_trans (le_of_eq ?_) (charge_sum T hs hr ht hk a ha _)
  apply tsum_congr
  intro v
  by_cases hv : P v
  · simp only [a,ite_eq_left hv,inter_assoc,inter_eq_self_of_subset_right (hp v hv).1]
  simp [a,hv]

/-- Tail among descendants.
The exit mass from cylinders above a multiple of the
target scale decays uniformly relative to the parent. -/
theorem exit_tail (hs : Sizes width lam) (hr : 0 < r) (ht : 0 < t) (hk : 0 < κ)
    (w : List ι) (P : List ι → Prop) (hp : ∀ v, P v →
      wordStrip T.F T.A v ⊆ wordStrip T.F T.A w ∧ t*r ≤ width v)
    (hex : ∀ v, T.ν (exitSet T width r v) ≤ ENNReal.ofReal E *
      ENNReal.ofReal ((r/width v)^κ) * T.ν (wordStrip T.F T.A v)) :
    (∑' v, if P v then T.ν (exitSet T width r v) else 0) ≤
      ENNReal.ofReal E * (ENNReal.ofReal ((1-lam^κ)⁻¹*t^(-κ)) * T.ν (wordStrip T.F T.A w)) := by
  have hh := descendant_sum T hs hr ht hk w univ P hp
  simp only [univ_inter] at hh
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro v
  by_cases hv : P v
  · simpa only [ite_eq_left hv,mul_assoc] using hex v
  simp [hv]

/-- Retained exit mass.
At each retained word keep the measure of its stopping set. -/
def retained (T : YoungStructure ψ X Y ι) (width : List ι → ℝ) (r L : ℝ) (w v : List ι) :=
  @ite ℝ≥0∞ (Eligible T width r w v ∧ width v ≤ L*r) (Classical.propDecidable _)
    (T.ν (exitSet T width r v)) 0

/-- Uniform truncation level.
The choice is independent of the scale and parent cylinder. -/
theorem truncation (lam E : ℝ) (hk : 0 < κ) :
    ∃ L : ℝ, 1 ≤ L ∧ E*((1-lam^κ)⁻¹ * L^(-κ)) ≤ 1/2 := by
  have hh := (tendsto_rpow_neg_atTop hk).const_mul (1-lam^κ)⁻¹
  have he := hh.const_mul E
  simp only [mul_zero] at he
  exact ((eventually_ge_atTop (1:ℝ)).and (he.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists

/-- Mass after truncation.
At least half the parent mass remains. The upper bound
obtained without truncation gives finiteness. -/
theorem retained_mass (hs : Sizes width lam) (hr : 0 < r) (hu : r ≤ 1)
    (hk : 0 < κ) (hE : 0 < E) (hL : 1 ≤ L) (hl : E*((1-lam^κ)⁻¹*L^(-κ)) ≤ 1/2)
    (hex : ∀ v, T.ν (exitSet T width r v) ≤ ENNReal.ofReal E *
      ENNReal.ofReal ((r/width v)^κ) * T.ν (wordStrip T.F T.A v))
    (w : List ι) (hw : r ≤ width w) :
    T.ν (wordStrip T.F T.A w) ≤ 2 * ∑' v, retained T width r L w v ∧
      (∑' v, retained T width r L w v) ≠ ⊤ := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let P := fun v => Eligible T width r w v ∧ L*r < width v
  let M := T.ν (wordStrip T.F T.A w)
  let S := ∑' v, retained T width r L w v
  have hf : M ≠ ⊤ := measure_ne_top _ _
  have ht := exit_tail hs hr (zero_lt_one.trans_le hL) hk w P
    (fun _ h => ⟨h.1.1,h.2.le⟩) hex
  rw [← mul_assoc,← ENNReal.ofReal_mul hE.le] at ht
  have hb := ht.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) M)
  have he : M ≤ S + ENNReal.ofReal (1/2)*M := by
    refine (exit_cover T hs hr hu hw).trans (le_trans ?_ (add_le_add_right hb S))
    unfold S
    rw [← tsum_add]
    apply tsum_le_tsum
    intro v
    by_cases h : Eligible T width r w v
    · rcases le_or_gt (width v) (L*r) with hv | hv <;>
        simp [retained,P,h,hv]
    simp [retained,P,h]
  constructor
  · have he' : M = ENNReal.ofReal (1/2)*M + ENNReal.ofReal (1/2)*M := by
      rw [← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hm : ENNReal.ofReal (1/2)*M ≤ S :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)).mp
        (by rw [← he',add_comm _ S]; exact he)
    change M ≤ 2*S
    rw [two_mul]
    exact he.trans (add_le_add le_rfl hm)
  have hu' := exit_tail hs hr one_pos hk w
    (fun v => Eligible T width r w v ∧ width v ≤ L*r)
    (fun _ h => ⟨h.1.1,by rw [one_mul]; exact h.1.2⟩) hex
  unfold retained
  refine ne_top_of_le_ne_top ?_ hu'
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)

end Cylinders
end
end Flows.Framework
