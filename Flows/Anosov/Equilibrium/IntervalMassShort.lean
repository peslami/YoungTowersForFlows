module

public import Flows.Anosov.Passages.TransversePowers

/-! # From a fixed fraction of short intervals to interval powers -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse
variable {I : Set ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {r c : ℝ}

/-- Short interval comparison.
Require a lower bound for subintervals of at least one eighth of the initial width. -/
def ShortMass (μ : Measure ℝ) (I : Set ℝ) (r c : ℝ) :=
  ∀ a ∈ I, ∀ b ∈ I, a < b → b-a < r → ∀ u v : ℝ, a ≤ u → v ≤ b → (b-a)/8 ≤ v-u →
    0 < μ.real (Icc u v) ∧ c * μ.real (Icc a b) ≤ μ.real (Icc u v)

/-- Uniform positive mass.
Cover the compact set of endpoint pairs by finitely many tests. -/
theorem ShortMass.fixed (h : ShortMass μ I r c) (hi : IsCompact I) (ho : OrdConnected I)
    (hr : 0 < r) :
    ∃ k > 0, ∀ u ∈ I, ∀ v ∈ I, r/8 ≤ v-u → k ≤ μ.real (Icc u v) := by
  let S := (I ×ˢ I) ∩ {z : ℝ × ℝ | r/8 ≤ z.2-z.1}
  have hS : IsCompact S := (hi.prod hi).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  suffices h' : ∃ k > 0, ∀ z ∈ S, k ≤ μ.real (Icc z.1 z.2) by
    obtain ⟨k,hk,g⟩ := h'
    exact ⟨k,hk,fun u hu v hv he => g (u,v) ⟨⟨hu,hv⟩,he⟩⟩
  apply hS.induction_on (p := fun T => ∃ k > 0, ∀ z ∈ T, k ≤ μ.real (Icc z.1 z.2))
  · exact ⟨1,one_pos,by simp⟩
  · rintro _ _ hs ⟨k,hk,g⟩
    exact ⟨k,hk,fun z hz => g z (hs hz)⟩
  · rintro _ _ ⟨a,ha,f⟩ ⟨b,hb,g⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    rintro z (hz|hz)
    · exact (min_le_left _ _).trans (f z hz)
    exact (min_le_right _ _).trans (g z hz)
  intro z hz
  let a := z.1 + r/32
  let b := z.1 + r/16
  have he : r/8 ≤ z.2-z.1 := hz.2
  have h₁ : z.1 < a := by unfold a; linarith
  have h₂ : a < b := by unfold a b; linarith
  have h₃ : b < z.2 := by unfold b; linarith
  have hu := ho.out hz.1.1 hz.1.2
  have hp := (h a (hu ⟨h₁.le,(h₂.trans h₃).le⟩) b (hu ⟨(h₁.trans h₂).le,h₃.le⟩)
    h₂ (by unfold a b; linarith) a b le_rfl le_rfl (by linarith)).1
  have hn : {p : ℝ × ℝ | p.1 < a ∧ b < p.2} ∈ 𝓝 z :=
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨h₁,h₃⟩
  exact ⟨_,mem_nhdsWithin_of_mem_nhds hn,_,hp,fun p h => measureReal_mono
    (Icc_subset_Icc h.1.le h.2.le)⟩

/-- All closed intervals.
Combine the short and long interval estimates. -/
theorem ShortMass.closed (h : ShortMass μ I r c) (hi : IsCompact I) (ho : OrdConnected I)
    (hr : 0 < r) (hc : 0 < c) :
    ∃ C > 0, C ≤ 1/2 ∧ ∀ a ∈ I, ∀ b ∈ I, a < b →
      ∀ u v : ℝ, a ≤ u → v ≤ b → (b-a)/8 ≤ v-u →
        0 < μ.real (Icc u v) ∧ C * μ.real (Icc a b) ≤ μ.real (Icc u v) := by
  obtain ⟨k,hk,h'⟩ := h.fixed hi ho hr
  let K := μ.real univ + 1
  have ht : 0 < K := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let C := min (1/2) (min c (k/K))
  have hC : 0 < C := lt_min (by norm_num) (lt_min hc (div_pos hk ht))
  refine ⟨C,hC,min_le_left _ _,?_⟩
  intro a ha b hb hab u v hu hv hd
  rcases lt_or_ge (b-a) r with hl|hl
  · obtain ⟨hp,hf⟩ := h a ha b hb hab hl u v hu hv hd
    exact ⟨hp,(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (min_le_left _ _)) measureReal_nonneg).trans hf⟩
  have hh := ho.out ha hb
  have hg := h' u (hh ⟨hu,by linarith⟩) v (hh ⟨by linarith,hv⟩) (by linarith)
  refine ⟨hk.trans_le hg,le_trans ?_ hg⟩
  have hf : μ.real (Icc a b) ≤ K := (measureReal_mono (subset_univ _)).trans
    (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_left hf hC.le).trans ((le_div_iff₀ ht).mp
    ((min_le_right _ _).trans (min_le_right _ _)))

/-- Power comparison.
Use an interior closed subinterval and iterate the quarter bound. -/
theorem ShortMass.bounds (h : ShortMass μ I r c) (hi : IsCompact I) (ho : OrdConnected I)
    (hr : 0 < r) (hc : 0 < c) : IntervalBounds μ I := by
  obtain ⟨C,hC,hC',g⟩ := h.closed hi ho hr hc
  have hb := hi.bddBelow
  have ht := hi.bddAbove
  have aux (D Q : Set ℝ) (hD : OrdConnected D) (hQ : OrdConnected Q)
      (hs : D ⊆ Q) (hq : Q ⊆ I) (hw : 0 < volume.real Q)
      (hl : volume.real Q / 4 ≤ volume.real D) :
      0 < μ.real D ∧ C * μ.real Q ≤ μ.real D := by
    have hd : 0 < volume.real D := (by positivity : 0 < volume.real Q/4).trans_le hl
    have hn : D.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro he
      simp only [he,measureReal_empty,lt_self_iff_false] at hd)
    have hn' := hn.mono hs
    have hq' := endpoints (hb.mono hq) (ht.mono hq)
    have hf := hs.trans hq
    rw [length_eq hQ hn' (hb.mono hq) (ht.mono hq)] at hw hl
    rw [length_eq hD hn (hb.mono hf) (ht.mono hf)] at hd hl
    let u := (3*sInf D+sSup D)/4
    let v := (sInf D+3*sSup D)/4
    have h₁ := csInf_le_csInf (hb.mono hq) hn hs
    have h₂ := csSup_le_csSup (ht.mono hq) hn hs
    have hu : Icc u v ⊆ D := (Icc_subset_Ioo (by unfold u; linarith)
      (by unfold v; linarith)).trans (inside hD hn)
    have he := closure_minimal hq hi.isClosed
    obtain ⟨hp,hf'⟩ := g _ (he (csInf_mem_closure hn' (hb.mono hq)))
      _ (he (csSup_mem_closure hn' (ht.mono hq))) (sub_pos.mp hw) u v
      (by unfold u; linarith) (by unfold v; linarith) (by unfold u v; linarith)
    exact ⟨hp.trans_le (measureReal_mono hu),
      (mul_le_mul_of_nonneg_left (measureReal_mono hq') hC.le).trans
        (hf'.trans (measureReal_mono hu))⟩
  have hh : Quarter μ I C := fun D Q hD hQ hs hq hw hl => (aux D Q hD hQ hs hq hw hl).2
  refine hh.intervalBounds hC hC' hi ?_
  intro Q hQ hq hn
  have hw := length_pos hn (hb.mono hq) (ht.mono hq)
  exact (aux Q Q hQ hQ Subset.rfl hq hw (by linarith)).1

end Flows.Anosov.Equilibrium
