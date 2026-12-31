module

public import Flows.Anosov.Records.RecordsCellBands

/-! # Small slices with the required margins -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {L l r η : ℝ}

/-- Tracking cores.
Require a common tracking bound in the chosen atlas. -/
def TracksCores (P : Parameters A) (L r : ℝ) :=
  ∃ hr : r ≤ P.r, ∀ U ∈ P.s, L ≤ U.r → ∀ n (R : Slice U n r),
    ∃ S : Itinerary A n, (widen R hr).Tracks P.s S ∧ InCores A U.r n S

/-- Short band.
Specify the narrow slice and the retained core conditions. -/
def Band.Short (Q : Band P n l) (r : ℝ) :=
  InCores A Q.U.r n Q.S ∧ ∃ hr : r ≤ P.r, ∃ R : Slice Q.U n r, Q.R = widen R hr

/-- Band construction.
Read the given endpoints in the tracked slice. -/
theorem TracksCores.bands (h : TracksCores P L r) :
    ∀ U ∈ P.s, L ≤ U.r → ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, ∀ a b c d l : ℝ, a < b → c < d →
        R.I = Icc a b → Icc c d ⊆ R.J →
        Icc a b ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
        l ≤ |coord S.f n b - coord S.f n a| →
        ∃ Q : Band P n l, Q.Short r ∧ Q.U = U ∧ Q.S = S ∧
          Q.a = a ∧ Q.b = b ∧ Q.c = c ∧ Q.d = d := by
  obtain ⟨hr,hs⟩ := h
  intro U hu hL n R
  obtain ⟨S,hS,hc⟩ := hs U hu hL n R
  refine ⟨S,?_⟩
  intro a b c d l hab hcd hi hj hx hy hl
  exact ⟨⟨U,_,S,hS,a,b,c,d,hab,hcd,hi,hj,hx,hy,hl⟩,⟨hc,hr,R,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Uniform margins.
Use the narrow cover to control every short band. -/
theorem short_slices (P : Parameters A) (hn : Narrow P.s L) (he : 0 < η) :
    ∃ r > 0, TracksCores P L r ∧
      ∀ l n (Q : Band P n l), Q.Short r → Margins Q η := by
  obtain ⟨a,ha,ha',ht⟩ := short_track P he hn
  obtain ⟨C,ν,hC,_,hw⟩ := Slice.tracked_widths P.s P.nonempty
  let r := min a (η/(C+1))
  have hr : 0 < r := lt_min ha (by positivity)
  have h₀ : r ≤ a := min_le_left _ _
  have h₁ : C*r < η := by
    have h₂ : r ≤ η/(C+1) := min_le_right _ _
    have h₃ := (le_div_iff₀' (by positivity : 0 < C+1)).mp h₂
    linarith
  refine ⟨r,hr,⟨h₀.trans ha',?_⟩,?_⟩
  · intro U hu hL n R
    obtain ⟨S,hS,hc,_⟩ := ht U hu n (widen R h₀)
    refine ⟨S,hS,?_⟩
    intro p hp i hi hi'
    obtain ⟨h₁,h₂⟩ := hc p hp i hi hi'
    exact ⟨h₁,h₂.trans_le hL⟩
  rintro l n Q ⟨hc,hR,R,heq⟩
  have ht' : R.Tracks P.s Q.S := by
    have h := Q.track
    rw [heq] at h
    exact h
  have hi : Icc Q.a Q.b ⊆ R.I := by
    have h := Q.first.ge
    rw [heq] at h
    exact h
  have hj : Icc Q.c Q.d ⊆ R.J := by
    have h := Q.second
    rw [heq] at h
    exact h
  have hb := hw r hr Q.U n R Q.S ht'
  refine ⟨?_,?_,?_,?_,fun _ hx _ hy => terminal_core Q le_rfl hc hx hy⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (band_terminal_labels Q le_rfl hc hx (left_mem_Icc.mpr Q.ver.le)).1
  · rintro _ ⟨y,hy,rfl⟩
    exact (band_terminal_labels Q le_rfl hc (left_mem_Icc.mpr Q.hor.le) hy).2
  · intro x hx z hz
    have h := (hb n le_rfl).1 x (hi hx) z (hi hz)
    simp only [tsub_self,Nat.cast_zero,mul_zero,exp_zero,mul_one] at h
    exact h.trans_lt h₁
  intro y hy v hv
  have h := (hb 0 (Nat.zero_le _)).2 y (hj hy) v (hj hv)
  simp only [coord,Nat.cast_zero,mul_zero,exp_zero,mul_one] at h
  exact h.trans_lt h₁

end Flows.Anosov.Scales
