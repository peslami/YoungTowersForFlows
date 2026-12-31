module

public import Flows.Anosov.RelativeMotion.RelativeFiniteBounds
public import Flows.Anosov.Visits.RelativeLiftSpeed

/-! # Length scale of unstable vectors -/

@[expose] public section
open Set Real Metric Manifold Bundle Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Two length comparisons.
Use the first coordinate to measure a strong unstable vector. -/
def Compares (A : Flow M) (b : Chart M) (C : ℝ) (p : M) :=
  ∀ v ∈ A.unstable p, A.len p v ≤ C * |(chartVector b p v).1.1| ∧
    |(chartVector b p v).1.1| ≤ C * A.len p v

/-- Local comparison.
Use a continuous local section of the unstable line. -/
theorem local_scale {b : Chart M} (hb : A.Adapted b) (p : M) (hp : p ∈ b.source) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 p, Compares A b C q := by
  let := A.smooth
  obtain ⟨S,v,ho,hs,hc,h⟩ := A.unstable_line p
  let L := fun x => A.len x (v x)
  let X := fun x => |(chartVector b x (v x)).1.1|
  have hv : ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p :=
    hc.continuousAt (ho.mem_nhds hs)
  have hL : ContinuousAt L p := A.len_continuous hv
  have hX : ContinuousAt X p := by
    have ht := (hb.2.1.contMDiffAt (b.open_source.mem_nhds hp)).continuousAt_tangentMap
      (by decide) (x₀ := (⟨p,v p⟩ : TangentBundle I₃ M))
    exact (((tangentBundleModelSpaceHomeomorph Iᶜ).continuous.continuousAt.comp
      (ht.comp (f := fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) hv)).snd.fst.fst).abs
  obtain ⟨hn,he⟩ := h p hs
  have h₁ : 0 < L p := A.len_pos _ hn
  have h₂ : 0 < X p := abs_pos.mpr (hb.unstable_slope hp hn (by
    rw [he]; exact Submodule.mem_span_singleton_self _)).1
  let C := max (L p / X p) (X p / L p) + 1
  have ha : L p < C * X p := (div_lt_iff₀ h₂).mp
    ((le_max_left _ _).trans_lt (lt_add_one _))
  have hb : X p < C * L p := (div_lt_iff₀ h₁).mp
    ((le_max_right _ _).trans_lt (lt_add_one _))
  refine ⟨C,?_⟩
  filter_upwards [ho.mem_nhds hs, hL.eventually_lt (hX.const_mul C) ha,
    hX.eventually_lt (hL.const_mul C) hb] with q hq ha hb
  intro w hw
  rw [(h q hq).2] at hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have he' : chartVector b q (a • v q) = a • chartVector b q (v q) := map_smul _ _ _
  rw [A.len_smul,he',Prod.smul_fst,Prod.smul_fst,smul_eq_mul,abs_mul,
    mul_left_comm C,mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left ha.le (abs_nonneg a),
    mul_le_mul_of_nonneg_left hb.le (abs_nonneg a)⟩

/-- Relaxed constant.
Increase both comparison bounds. -/
theorem Compares.mono {b : Chart M} {p : M} {C D : ℝ} (h : Compares A b C p) (hd : C ≤ D) :
    Compares A b D p := by
  intro v hv
  exact ⟨(h v hv).1.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _)),
    (h v hv).2.trans (mul_le_mul_of_nonneg_right hd (A.len_nonneg _ _))⟩

/-- Compact comparison.
Use compactness of a subset of the chart source. -/
theorem compact_scale {b : Chart M} (hb : A.Adapted b) {K : Set M}
    (hK : IsCompact K) (hs : K ⊆ b.source) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, Compares A b C p := by
  have hh : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ _ in 𝓝 (0:ℝ), ∀ p ∈ K, Compares A b C p := by
    apply Charts.uniform hK
    · exact fun _ _ h _ _ h' => h'.mono h
    intro p hp
    obtain ⟨C,h⟩ := local_scale hb p (hs hp)
    exact ⟨C,tendsto_snd.eventually h⟩
  obtain ⟨C,hC,h⟩ := hh
  exact ⟨C,hC,h.self_of_nhds⟩

/-- Uniform arc scale.
Use one constant in the outer sets of the finite atlas. -/
theorem arc_scale (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U ∈ s, ∀ p ∈ U.outerBox, Compares A U.b C p := by
  classical
  have hh (U : Box A) := compact_scale U.adapted U.compact_outer (fun _ hp => hp.1)
  choose C hC h using hh
  obtain ⟨V,_,hv⟩ := Finset.exists_max_image s C hn
  exact ⟨C V,hC _,fun U hU p hp => (h U p hp).mono (hv U hU)⟩

end Flows.Anosov.Relative
