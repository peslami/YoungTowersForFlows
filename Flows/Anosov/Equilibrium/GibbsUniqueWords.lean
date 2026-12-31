module

public import Flows.Anosov.Equilibrium.GibbsUniqueCores
public import Flows.Anosov.Equilibrium.GibbsEntropyCells

/-! # Disjoint neighborhoods of finite itineraries -/

@[expose] public section
open Function Set Metric Filter Real MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ ν : Measure M} {ε : ℝ}
variable [ChartedSpace Space M] {A : Flow M} {n : ℕ} {q b : Partition M} {r : ℝ}

/-- Integer orbit ball.
Use the first n samples starting at time zero. -/
def orbitBall (A : Flow M) (n : ℕ) (r : ℝ) (x : M) : Set M :=
  {y | ∀ k : ℕ, k < n → dist (A.act k x) (A.act k y) < r}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Openness of orbit balls. -/
theorem open_orbitBall (A : Flow M) (n : ℕ) (r : ℝ) (x : M) :
    IsOpen (A.orbitBall n r x) := by
  have he : A.orbitBall n r x = ⋂ k : Fin n, {y | dist (A.act k.val x) (A.act k.val y) < r} := by
    ext y
    simp [orbitBall,Fin.forall_iff]
  rw [he]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt (continuous_const.dist (A.spatial i.val).continuous) continuous_const)

/-- Orbit neighborhood of a joint cell.
For each original word and each auxiliary word take the union of
orbit balls centered in the joint cell. -/
def cellTube (A : Flow M) (q b : Partition M) (n : ℕ) (r : ℝ)
    (w : Fin n → Fin b.k) (v : Fin n → Fin q.k) :=
  ⋃ x : {x | A.word b n x = w ∧ A.word q n x = v}, A.orbitBall n r x.val

omit [BorelSpace M] in
/-- Separation at a fixed auxiliary word.
An intersection would give two distinct original labels closer than
the prescribed separation at one of the sample times. -/
theorem cellTube_disjoint (A : Flow M)
    (hs : ∀ x y, b.code x = b.code y → dist x y < 2*r → q.code x = q.code y)
    (w : Fin n → Fin b.k) :
    Set.Pairwise (univ : Set (Fin n → Fin q.k)) (Disjoint on A.cellTube q b n r w) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp hz'
  apply hij
  rw [← x.property.2,← y.property.2]
  funext k
  have he := congrFun (x.property.1.trans y.property.1.symm) k
  unfold word at he ⊢
  simp only [iterate_time_one] at he ⊢
  exact hs _ _ he (by linarith only [hx k k.isLt,hy k k.isLt,
    dist_triangle_right (A.act k.val x.val) (A.act k.val y.val) (A.act k.val z)])

/-- Entropy bound for an arbitrary competing measure.
Integrate the comparison function against the reference measure μ.
The entropy and orbit integral on the left use the competitor ν. -/
theorem orbit_entropy [IsFiniteMeasure ν] (hn : ν univ = 1)
    (hs : ∀ x y, b.code x = b.code y → dist x y < 2*r → q.code x = q.code y)
    {Z W : M → ℝ} (hi : Integrable Z ν) (hw : Integrable W μ) (hp : ∀ x, 0 ≤ W x)
    {T : ℝ} (hu : (∫ x, W x ∂μ) ≤ exp T)
    (hl : ∀ x, exp (Z x) ≤ ∫ y in A.orbitBall n r x, W y ∂μ) :
    A.refinedEntropy ν q n + (∫ x, Z x ∂ν) ≤ A.refinedEntropy ν b n + T := by
  let w := fun j i => (∫ y in A.cellTube q b n r j i, W y ∂μ) / exp T
  have h₁ (j i) : 0 ≤ w j i :=
    div_nonneg (integral_nonneg hp) (exp_pos _).le
  have h₂ (j) : ∑ i, w j i ≤ 1 := by
    have hm (i) : MeasurableSet (A.cellTube q b n r j i) :=
      by unfold cellTube; exact (isOpen_iUnion fun x => A.open_orbitBall _ _ _).measurableSet
    unfold w
    rw [← Finset.sum_div,div_le_one (exp_pos _),
      ← integral_biUnion_finset Finset.univ (fun i _ => hm i)
        (by simpa only [Finset.coe_univ] using A.cellTube_disjoint hs j) (fun _ _ => hw.integrableOn)]
    exact (setIntegral_le_integral hw (ae_of_all _ hp)).trans hu
  have h₃ (x) : exp (Z x - T) ≤ w (A.word b n x) (A.word q n x) := by
    rw [exp_sub]
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    refine (hl x).trans (setIntegral_mono_set hw.integrableOn (ae_of_all _ hp) ?_)
    exact Eventually.of_forall (subset_iUnion
      (fun z : {z | A.word b n z = A.word b n x ∧ A.word q n z = A.word q n x} =>
        A.orbitBall n r z.val) ⟨x,rfl,rfl⟩)
  have he := Cells.weighted_pair hn (A.measurable_word q n) (A.measurable_word b n)
    (Z := fun x => Z x - T) (hi.sub (integrable_const _)) h₁ h₂ h₃
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul,
    measureReal_def,hn,ENNReal.toReal_one,one_mul] at he
  rw [word_entropy,word_entropy]
  linarith only [he]

end Flows.Anosov.Flow
