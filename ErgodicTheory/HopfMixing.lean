module
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! # Mixing from weak limits

The Hopf argument for mixing (Babillot; Coudène, Hasselblatt and Troubetzkoy).
If every square integrable function that is constant along two relations `r` and
`s` is constant, and if the orbits of related points approach each other in the
future for `r` and in the past for `s`, then the map is mixing. -/

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Uniformity

noncomputable section
namespace HopfMixing

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak convergence of a sequence along a filter. -/
def WeakLim (F : Filter ℕ) (u : ℕ → E) (g : E) : Prop :=
  ∀ φ : E, Tendsto (fun n => ⟪u n, φ⟫) F (𝓝 ⟪g, φ⟫)

theorem WeakLim.sub {F : Filter ℕ} {u v : ℕ → E} {g h : E} (hu : WeakLim F u g)
    (hv : WeakLim F v h) : WeakLim F (fun n => u n - v n) (g - h) := fun φ => by
  simpa only [inner_sub_left] using (hu φ).sub (hv φ)

theorem WeakLim.norm_le {F : Filter ℕ} [F.NeBot] {u : ℕ → E} {g : E} (h : WeakLim F u g)
    {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) : ‖g‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hu 0)
  have hs : ⟪g, g⟫ ≤ R * ‖g‖ := le_of_tendsto (h g) (Eventually.of_forall fun n =>
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _)))
  rw [real_inner_self_eq_norm_mul_norm] at hs
  by_contra hn
  have hn' := not_le.1 hn
  exact absurd hs (not_le.2 (mul_lt_mul_of_pos_right hn' (hR.trans_lt hn')))

variable [CompleteSpace E]

/-- Bounded sequences have weak limits along ultrafilters. -/
theorem exists_weakLim (F : Ultrafilter ℕ) {u : ℕ → E} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ g : E, WeakLim (F : Filter ℕ) u g := by
  let v : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have hc := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 R
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds' (F.map v) (by
    refine Ultrafilter.mem_map.2 (univ_mem' fun n => ?_)
    simpa [v] using hu n)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual x), fun φ => ?_⟩
  have h : Tendsto (fun n => v n φ) F (𝓝 (x φ)) :=
    ((WeakDual.eval_continuous φ).tendsto x).comp hx
  simpa [v] using h

/-- Mazur: a weak limit is in the closure of every convex set that contains the
late terms. -/
theorem WeakLim.mem_closure {F : Filter ℕ} [F.NeBot] {u : ℕ → E} {g : E} (h : WeakLim F u g)
    {C : Set E} (hC : Convex ℝ C) (hu : ∀ᶠ n in F, u n ∈ C) : g ∈ closure C := by
  by_contra hg
  obtain ⟨f, c, hf, hc⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hg
  have hφ (a : E) : ⟪a, (InnerProductSpace.toDual ℝ E).symm f⟫ = f a := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hl : f g ≤ c := by
    rw [← hφ]
    refine le_of_tendsto (h _) ?_
    filter_upwards [hu] with n hn
    rw [hφ]
    exact (hf _ (subset_closure hn)).le
  exact absurd hc (not_lt.2 hl)

end Hilbert

section Saturation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → X → Prop}

/-- The function agrees at any two related points of a set of full measure. -/
def Saturated (μ : Measure X) (r : X → X → Prop) (g : X → ℝ) : Prop :=
  ∃ Y : Set X, (∀ᵐ x ∂μ, x ∈ Y) ∧ ∀ x ∈ Y, ∀ y ∈ Y, r x y → g x = g y

theorem Saturated.congr {f g : X → ℝ} (h : Saturated μ r f) (he : f =ᵐ[μ] g) :
    Saturated μ r g := by
  obtain ⟨Y, hY, hf⟩ := h
  refine ⟨{x | x ∈ Y ∧ f x = g x}, hY.and he, ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hr
  rw [← hx', ← hy', hf x hx y hy hr]

theorem isClosed_saturated : IsClosed {g : Lp ℝ 2 μ | Saturated μ r g} := by
  refine IsSeqClosed.isClosed ?_
  intro u g hu hg
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  choose Y hY hs using hu
  refine ⟨{x | (∀ n, x ∈ Y n) ∧ Tendsto (fun i => u (ns i) x) atTop (𝓝 (g x))}, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hY, hae] with x hx hx' using ⟨hx, hx'⟩
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hr
    exact tendsto_nhds_unique hx' (hy'.congr fun i => (hs _ x (hx _) y (hy _) hr).symm)

theorem convex_saturated : Convex ℝ {g : Lp ℝ 2 μ | Saturated μ r g} := by
  rintro f ⟨Y, hY, hf⟩ g ⟨Z, hZ, hg⟩ a b _ _ _
  refine Saturated.congr (f := fun x => a * f x + b * g x)
    ⟨Y ∩ Z, hY.and hZ, fun x hx y hy hr => ?_⟩ ?_
  · change a * f x + b * g x = a * f y + b * g y
    rw [hf x hx.1 y hy.1 hr, hg x hx.2 y hy.2 hr]
  · filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
      with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    rfl

/-- Weak limits of the images of one function whose values at related points
approach each other. -/
theorem saturated_of_weakLim_good {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {S : ℕ → X → X}
    {φ : X → ℝ} {u : ℕ → Lp ℝ 2 μ} (hu : ∀ n, u n =ᵐ[μ] φ ∘ S n)
    (hr : ∀ x y, r x y → Tendsto (fun n => φ (S n x) - φ (S n y)) atTop (𝓝 0))
    {g : Lp ℝ 2 μ} (hg : WeakLim F u g) : Saturated μ r g := by
  let C (N : ℕ) : Set (Lp ℝ 2 μ) := {h | ∃ h₀ : X → ℝ, h =ᵐ[μ] h₀ ∧
    ∀ x y c, (∀ n ≥ N, |φ (S n x) - φ (S n y)| ≤ c) → |h₀ x - h₀ y| ≤ c}
  have hC (N : ℕ) : Convex ℝ (C N) := by
    rintro f ⟨f₀, hf, hf'⟩ k ⟨k₀, hk, hk'⟩ a b ha hb hab
    refine ⟨fun x => a * f₀ x + b * k₀ x, ?_, fun x y c hc => ?_⟩
    · filter_upwards [Lp.coeFn_add (a • f) (b • k), Lp.coeFn_smul a f, Lp.coeFn_smul b k, hf, hk]
        with x h₁ h₂ h₃ h₄ h₅
      rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, h₅]
      rfl
    · have h₁ := hf' x y c hc
      have h₂ := hk' x y c hc
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> nlinarith
  have hmem (N : ℕ) : g ∈ closure (C N) := hg.mem_closure (hC N) (by
    filter_upwards [hF (eventually_ge_atTop N)] with n hn
    exact ⟨φ ∘ S n, hu n, fun x y c h => h n hn⟩)
  have hex (N : ℕ) : ∃ h ∈ C N, dist g h < 1 / ((N : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (hmem N) _ (by positivity)
  choose h hh hd using hex
  choose h₀ he hb using hh
  have ht : Tendsto h atTop (𝓝 g) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hd n).le
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨{x | (∀ N, h N x = h₀ N x) ∧ Tendsto (fun i => h (ns i) x) atTop (𝓝 (g x))}, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 he, hae] with x h₁ h₂ using ⟨h₁, h₂⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hr x y hxy) ε hε)
  rw [Real.dist_eq]
  refine le_of_tendsto (hx'.sub hy').abs ?_
  filter_upwards [hns.tendsto_atTop.eventually_ge_atTop N] with i hi
  rw [hx, hy]
  exact hb _ x y ε fun n hn => by simpa [Real.dist_eq] using (hN n (hi.trans hn)).le

/-- Approximation: it is enough to know the weak limits for a dense set. -/
theorem saturated_of_weakLim (F : Ultrafilter ℕ) {U : ℕ → Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ}
    {D : Set (Lp ℝ 2 μ)} (hD : Dense D)
    (hgood : ∀ f ∈ D, ∀ g, WeakLim F (fun n => U n f) g → Saturated μ r g)
    {f g : Lp ℝ 2 μ} (hg : WeakLim F (fun n => U n f) g) : Saturated μ r g := by
  obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 (hD f)
  choose w hw using fun l => exists_weakLim F (u := fun n => U n (v l)) (R := ‖v l‖)
    (fun n => ((U n).norm_map _).le)
  have ht : Tendsto w atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hvf)
    exact ((hw l).sub hg).norm_le fun n => by rw [← map_sub, (U n).norm_map]
  exact isClosed_saturated.mem_of_tendsto ht (Eventually.of_forall fun l => hgood _ (hv l) _ (hw l))

end Saturation

section Mixing
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The isometry `f ↦ f ∘ T ^ n` of the square integrable functions. -/
def koopman {T : X → X} (hT : MeasurePreserving T μ μ) (n : ℕ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ T^[n] (hT.iterate n)

theorem koopman_ae {T : X → X} (hT : MeasurePreserving T μ μ) (n : ℕ) (f : Lp ℝ 2 μ) :
    koopman hT n f =ᵐ[μ] f ∘ T^[n] :=
  Lp.coeFn_compMeasurePreserving f (hT.iterate n)

/-- Saturated functions stay saturated when they are moved by the map. -/
theorem Saturated.koopman {T : X → X} (hT : MeasurePreserving T μ μ) {r : X → X → Prop}
    (hr : ∀ x y, r x y → r (T x) (T y)) {f : Lp ℝ 2 μ} (hf : Saturated μ r f) (n : ℕ) :
    Saturated μ r (koopman hT n f) := by
  obtain ⟨Y, hY, h⟩ := hf
  have hi : ∀ n x y, r x y → r (T^[n] x) (T^[n] y) := by
    intro n
    induction n with
    | zero => exact fun x y h => h
    | succ n ih =>
      intro x y hxy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hr _ _ (ih x y hxy)
  exact Saturated.congr (f := f ∘ T^[n]) ⟨T^[n] ⁻¹' Y, (hT.iterate n).quasiMeasurePreserving.ae hY,
    fun x hx y hy hxy => h _ hx _ hy (hi n x y hxy)⟩ (koopman_ae hT n f).symm

variable {T : X ≃ᵐ X}

theorem koopman_symm (hT : MeasurePreserving T μ μ) (n : ℕ) (f : Lp ℝ 2 μ) :
    koopman hT n (koopman (hT.symm T) n f) = f := by
  apply Lp.ext
  have h := (hT.iterate n).quasiMeasurePreserving.ae_eq_comp (koopman_ae (hT.symm T) n f)
  filter_upwards [koopman_ae hT n (koopman (hT.symm T) n f), h] with x h₁ h₂
  rw [h₁, h₂]
  simp only [Function.comp_apply]
  congr 1
  exact Function.LeftInverse.iterate T.symm_apply_apply n x

theorem inner_koopman (hT : MeasurePreserving T μ μ) (n : ℕ) (f g : Lp ℝ 2 μ) :
    ⟪koopman hT n f, g⟫ = ⟪f, koopman (hT.symm T) n g⟫ := by
  conv_lhs => rw [← koopman_symm hT n g]
  exact (koopman hT n).inner_map_map f _

/-- **Mixing from weak limits.**  The functions of a dense set `D` have
representatives whose values at the points of related orbits approach each other,
in the future for `r` and in the past for `s`.  If the functions that are
saturated for both relations are constant, then the map is mixing. -/
theorem mixing_of_dense [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {r s : X → X → Prop}
    (hrT : ∀ x y, r x y → r (T.symm x) (T.symm y))
    {D : Set (Lp ℝ 2 μ)} (hD : Dense D)
    (hr : ∀ f ∈ D, ∃ φ : X → ℝ, f =ᵐ[μ] φ ∧
      ∀ x y, r x y → Tendsto (fun n => φ (T^[n] x) - φ (T^[n] y)) atTop (𝓝 0))
    (hs : ∀ f ∈ D, ∃ φ : X → ℝ, f =ᵐ[μ] φ ∧
      ∀ x y, s x y → Tendsto (fun n => φ (T.symm^[n] x) - φ (T.symm^[n] y)) atTop (𝓝 0))
    (hc : ∀ g : Lp ℝ 2 μ, Saturated μ r g → Saturated μ s g → ∃ c : ℝ, g =ᵐ[μ] fun _ => c)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => μ (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ A * μ B)) := by
  let one : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1
  have key (f φ : Lp ℝ 2 μ) (hf : ⟪f, one⟫ = 0) :
      Tendsto (fun n => ⟪koopman hT n f, φ⟫) atTop (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro F hF
    obtain ⟨g, hg⟩ := exists_weakLim F (u := fun n => koopman hT n f) (R := ‖f‖)
      fun n => ((koopman hT n).norm_map f).le
    obtain ⟨g', hg'⟩ := exists_weakLim F (u := fun n => koopman (hT.symm T) n g) (R := ‖g‖)
      fun n => ((koopman (hT.symm T) n).norm_map g).le
    have h₁ : Saturated μ r g := saturated_of_weakLim F hD (fun v hv w hw => by
      obtain ⟨ψ, he, hψ⟩ := hr v hv
      exact saturated_of_weakLim_good hF (S := fun n => T^[n]) (φ := ψ) (fun n =>
        (koopman_ae hT n v).trans ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp he)) hψ hw) hg
    have h₂ : Saturated μ s g' := saturated_of_weakLim F hD (fun v hv w hw => by
      obtain ⟨ψ, he, hψ⟩ := hs v hv
      exact saturated_of_weakLim_good hF (S := fun n => T.symm^[n]) (φ := ψ) (fun n =>
        (koopman_ae (hT.symm T) n v).trans
          (((hT.symm T).iterate n).quasiMeasurePreserving.ae_eq_comp he)) hψ hw) hg'
    have h₃ : Saturated μ r g' := isClosed_saturated.closure_subset
      (hg'.mem_closure convex_saturated
        (Eventually.of_forall fun n => h₁.koopman (hT.symm T) hrT n))
    obtain ⟨c, hc'⟩ := hc g' h₃ h₂
    have hone : g' = c • one := by
      apply Lp.ext
      filter_upwards [hc', Lp.coeFn_smul c one,
        indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _)
          (c := (1:ℝ))] with x e₁ e₂ e₃
      rw [e₁, e₂, Pi.smul_apply, e₃]
      simp
    have hz : ⟪g, g⟫ = 0 := by
      have l₁ : Tendsto (fun n => ⟪koopman hT n f, g⟫) F (𝓝 ⟪g, g⟫) := hg g
      have l₂ : Tendsto (fun n => ⟪koopman hT n f, g⟫) F (𝓝 ⟪f, g'⟫) := by
        simp_rw [inner_koopman hT, real_inner_comm _ f]
        exact hg' f
      rw [tendsto_nhds_unique l₁ l₂, hone, inner_smul_right, hf, mul_zero]
    have hg0 : g = 0 := inner_self_eq_zero.1 hz
    simpa [hg0] using hg φ
  let a : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ _) 1
  let b : Lp ℝ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ _) 1
  have hb : ⟪b - μ.real B • one, one⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
    simp
  have hn (n : ℕ) : ⟪koopman hT n (b - μ.real B • one), a⟫ =
      μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B := by
    have e₁ : koopman hT n b = indicatorConstLp 2 (hB.preimage (hT.iterate n).measurable)
        (measure_ne_top μ _) 1 :=
      Lp.indicatorConstLp_compMeasurePreserving hB (measure_ne_top μ _) (1:ℝ) (hT.iterate n)
    have e₂ : koopman hT n one = one :=
      Lp.indicatorConstLp_compMeasurePreserving MeasurableSet.univ (measure_ne_top μ _) (1:ℝ)
        (hT.iterate n)
    rw [map_sub, LinearIsometry.map_smul, e₁, e₂, inner_sub_left, real_inner_smul_left,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_comm, univ_inter, mul_comm]
  have hreal : Tendsto (fun n => μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
    have h := (key _ a hb).add_const (μ.real A * μ.real B)
    rw [zero_add] at h
    exact h.congr fun n => by rw [hn, sub_add_cancel]
  rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)), ENNReal.toReal_mul]
  exact hreal

end Mixing

section Metric
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- The indicator function of a measurable set is approximated in mean square by
uniformly continuous functions. -/
theorem exists_uniformContinuous_near [IsFiniteMeasure μ] (c : ℝ) {s : Set X}
    (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : X → ℝ, eLpNorm (φ - s.indicator fun _ => c) 2 μ ≤ ε ∧
      UniformContinuous φ ∧ MemLp φ 2 μ := by
  obtain ⟨η, hη, h⟩ := exists_eLpNorm_indicator_le (μ := μ) (by norm_num : (2:ℝ≥0∞) ≠ ∞) c hε
  have hη' : ((η : ℝ≥0∞) / 2) ≠ 0 := by simpa using hη.ne'
  obtain ⟨F, hFs, hF, hμF⟩ := hs.exists_isClosed_sdiff_lt (measure_ne_top μ s) hη'
  have hlt := (tendsto_measure_thickening_of_isClosed (μ := μ)
    ⟨1, one_pos, measure_ne_top μ _⟩ hF).eventually_lt_const
      (ENNReal.lt_add_right (measure_ne_top μ F) hη')
  obtain ⟨δ, hδ, hδ0⟩ := (hlt.and self_mem_nhdsWithin).exists
  replace hδ0 : 0 < δ := hδ0
  let N := (s \ F) ∪ (Metric.thickening δ F \ F)
  have hN : MeasurableSet N :=
    (hs.diff hF.measurableSet).union (Metric.isOpen_thickening.measurableSet.diff hF.measurableSet)
  have hμN : μ N ≤ η := by
    refine (measure_union_le _ _).trans ?_
    have h₂ : μ (Metric.thickening δ F \ F) ≤ η / 2 := by
      rw [measure_sdiff (Metric.self_subset_thickening hδ0 F) hF.measurableSet.nullMeasurableSet
        (measure_ne_top μ F)]
      exact tsub_le_iff_left.2 hδ.le
    exact (add_le_add hμF.le h₂).trans (ENNReal.add_halves _).le
  have hl := lipschitzWith_thickenedIndicator hδ0 F
  have hu : UniformContinuous fun x => c * (thickenedIndicator hδ0 F x : ℝ) :=
    (NNReal.isometry_coe.uniformContinuous.comp hl.uniformContinuous).const_mul' c
  refine ⟨fun x => c * (thickenedIndicator hδ0 F x : ℝ), ?_, hu, ?_⟩
  · refine (eLpNorm_mono (hu.continuous.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator hs)) fun x => ?_).trans (h N hμN hN.nullMeasurableSet)
    have h1 : (thickenedIndicator hδ0 F x : ℝ) ≤ 1 := by
      exact_mod_cast thickenedIndicator_le_one hδ0 F x
    have h0 : 0 ≤ (thickenedIndicator hδ0 F x : ℝ) := NNReal.coe_nonneg _
    by_cases hx : x ∈ F
    · have e : (thickenedIndicator hδ0 F x : ℝ) = 1 := by
        rw [thickenedIndicator_one hδ0 F hx, NNReal.coe_one]
      simp only [Pi.sub_apply, indicator_of_mem (hFs hx), e, mul_one, sub_self, norm_zero]
      exact norm_nonneg _
    by_cases hxs : x ∈ s
    · have hxN : x ∈ N := Or.inl ⟨hxs, hx⟩
      simp only [Pi.sub_apply, indicator_of_mem hxs, indicator_of_mem hxN, Real.norm_eq_abs]
      rw [← mul_sub_one, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    by_cases hxt : x ∈ Metric.thickening δ F
    · have hxN : x ∈ N := Or.inr ⟨hxt, hx⟩
      simp only [Pi.sub_apply, indicator_of_notMem hxs, indicator_of_mem hxN, Real.norm_eq_abs,
        sub_zero]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, h1⟩)
    · have e : (thickenedIndicator hδ0 F x : ℝ) = 0 := by
        rw [thickenedIndicator_zero hδ0 F hxt, NNReal.coe_zero]
      simp only [Pi.sub_apply, indicator_of_notMem hxs, e, mul_zero, sub_self, norm_zero]
      exact norm_nonneg _
  · refine MemLp.of_bound hu.continuous.aestronglyMeasurable |c| (Eventually.of_forall fun x => ?_)
    have h1 : (thickenedIndicator hδ0 F x : ℝ) ≤ 1 := by
      exact_mod_cast thickenedIndicator_le_one hδ0 F x
    rw [Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
    exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- The uniformly continuous functions are dense in the square integrable functions. -/
theorem dense_uniformContinuous [IsFiniteMeasure μ] :
    Dense {f : Lp ℝ 2 μ | ∃ φ : X → ℝ, UniformContinuous φ ∧ f =ᵐ[μ] φ} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨φ, h, hu, hm⟩ := (Lp.memLp f).induction_dense (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (fun φ => UniformContinuous φ ∧ MemLp φ 2 μ)
    (fun c s hs _ ε hε => exists_uniformContinuous_near c hs hε)
    (fun φ ψ hφ hψ => ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩) hε.ne'
  refine ⟨hm.toLp φ, ⟨φ, hu, hm.coeFn_toLp⟩, ?_⟩
  rw [Metric.mem_closedEBall, edist_comm, Lp.edist_def]
  refine (eLpNorm_congr_ae ?_).trans_le h
  filter_upwards [hm.coeFn_toLp] with x hx
  simp [hx]

/-- The distance between the orbits of the two points tends to zero. -/
def Asymptotic (T : X → X) (x y : X) : Prop :=
  Tendsto (fun n : ℕ => dist (T^[n] x) (T^[n] y)) atTop (𝓝 0)

omit [MeasurableSpace X] [BorelSpace X] in
theorem Asymptotic.tendsto {T : X → X} {x y : X} (h : Asymptotic T x y) {φ : X → ℝ}
    (hφ : UniformContinuous φ) :
    Tendsto (fun n => φ (T^[n] x) - φ (T^[n] y)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (T^[n] x, T^[n] y)) atTop (𝓤 X) :=
    tendsto_uniformity_iff_dist_tendsto_zero.2 h
  have h₂ := tendsto_uniformity_iff_dist_tendsto_zero.1 (Tendsto.comp hφ h₁)
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h₂

/-- **Mixing from weak limits in a metric space.**  If every square integrable
function that is constant along the pairs of points with asymptotic orbits, in the
future and in the past, is constant, then the map is mixing. -/
theorem mixing_of_asymptotic [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ)
    (hc : ∀ g : Lp ℝ 2 μ, Saturated μ (Asymptotic T) g → Saturated μ (Asymptotic T.symm) g →
      ∃ c : ℝ, g =ᵐ[μ] fun _ => c)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => μ (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ A * μ B)) := by
  refine mixing_of_dense hT (fun x y h => ?_) dense_uniformContinuous
    (fun f ⟨φ, hφ, he⟩ => ⟨φ, he, fun x y h => h.tendsto hφ⟩)
    (fun f ⟨φ, hφ, he⟩ => ⟨φ, he, fun x y h => h.tendsto hφ⟩) hc hA hB
  rw [Asymptotic, ← tendsto_add_atTop_iff_nat 1]
  simpa only [Asymptotic, Function.iterate_succ_apply, T.apply_symm_apply] using h

end Metric
end HopfMixing
end
