module

public import Flows.Anosov.Records.RecordsUpperRecords
public import Flows.Anosov.Scales.VisitsEnlarge

/-! # Displacements at one scale -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
open Real Flows.Anosov.Visits ArcPartitions
variable {I : ArcCell} {l d η C c : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {J Jplus Z Y : Set ℝ} {ν σ : Measure ℝ} [IsFiniteMeasure ν]
    {F : ArcPartitions I f l} {τ : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- Assigned triples.
Read the two coordinates and the relative size at the assigned predecessor. -/
def Assignment.triples (G : Assignment F h s d Z Y ν σ τ c) (x : ℝ) :=
  (G.family (G.label x)).triples (s (G.label x).val.1 (G.label x).val.2 / d)

/-- Movement inequalities.
Use the parent bound and the stopping bound on the same triple. -/
theorem Assignment.movements (G : Assignment F h s d Z Y ν σ τ c)
    (hd : d ∈ Ioc 0 1) (hη : 0 ≤ η) (hC : 1 ≤ C)
    (hs : ∀ n Q, 0 ≤ s n Q)
    (hu : ∀ n, ∀ Q ∈ (F.atBlock n).cells, Record h n Q.labels →
      (Q.labels ∩ Y).Nonempty → CellUpper τ Jplus η C (s n Q) Q)
    (hz : MeasurableSet Z) :
    ∀ᵐ x ∂ν.restrict Z, ∀ᵐ p ∂G.triples x, p.1 ∈ I.closed ∧ p.2.1 ∈ I.closed ∧ 1 ≤ p.2.2 ∧
      Movement τ Jplus η C d x p.1 p.2.2 ∧ Movement τ Jplus η C d p.1 p.2.1 1 ∧
      ∀ y ∈ Jplus, ∀ z ∈ Jplus, |τ p.1 p.2.1 y z| ≤ C*d := by
  rw [ae_restrict_iff' hz]
  filter_upwards [G.earlier] with x hx
  intro hx'
  let j := G.label x
  let r := s j.val.1 j.val.2 / d
  have hq := j.property.1
  have h₁ := hu _ _ hq.1 hq.2.1 hq.2.2.1
  have h₀ := zero_le_one.trans hC
  have hr : 1 ≤ r := (one_le_div hd.1).mpr hq.above.le
  have he : d * r = s j.val.1 j.val.2 := by rw [mul_comm,div_mul_cancel₀ _ hd.1.ne']
  filter_upwards [(G.family j).together r] with p hp
  obtain ⟨i,hi,hj,hp⟩ := hp
  rw [G.piece] at hi hj
  have hu' : i.val.2.labels ⊆ I.closed :=
    ((F.atBlock i.val.1).sub _ i.property.1).trans Ico_subset_Icc_self
  obtain ⟨a,ha,hfirst⟩ := i.property.2.2
  have hrec := hfirst.1.1
  rw [cell,(F.atBlock i.val.1).containing_eq i.property.1 ha.1] at hrec
  have h₂ := hu _ _ i.property.1 hrec ⟨a,ha⟩
  have hsmall := (selected_scale i hi).2
  rw [hp]
  refine ⟨hu' hi,hu' hj,hr,?_,?_,?_⟩
  · exact h₁.movement h₀ hη (hs _ _) he.ge (he.le.trans h₁.size)
      (hx hx').1.2 (i.property.2.1 hi)
  · exact h₂.movement h₀ hη (hs _ _) (by rwa [mul_one])
      (by rw [mul_one]; exact hd.2.trans hC) hi hj
  intro y hy z hz
  exact (h₂.absolute _ hi _ hj _ hy _ hz).trans (mul_le_mul_of_nonneg_left hsmall h₀)

/-- Empty initial set.
All assertions on the restricted measure are vacuous. -/
theorem empty_displacements (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (I J : Set ℝ)
    (ν σ : Measure ℝ) (w : ℝ → ℝ → ℝ) :
    Displacements τ I J ∅ ν σ w := by
  refine ⟨1,1,1,1,1,1,one_pos,one_pos,one_pos,one_pos,one_pos,one_pos,?_⟩
  intro d hd _
  refine ⟨fun _ => 0,measurable_const,by simp,by simp,by simp,?_⟩
  intro ε hε E _ _ m hm
  simp [displacementJoint,initialWeight,ImageBound,firstImage,secondImage]

variable {κ R H a L W ε₀ B : ℝ} {K : ℕ} {w : ℝ → ℝ → ℝ}

/-- At a prescribed scale.
Combine the movement and image estimates with the square bound. -/
theorem Assignment.at_scale (G : Assignment F h s d Z Y ν σ τ c)
    (hd : d ∈ Ioc 0 1) (hη : 0 ≤ η) (hC : 1 ≤ C)
    (hs : ∀ n Q, 0 ≤ s n Q)
    (hu : ∀ n, ∀ Q ∈ (F.atBlock n).cells, Record h n Q.labels →
      (Q.labels ∩ Y).Nonempty → CellUpper τ Jplus η C (s n Q) Q)
    (hz : MeasurableSet Z) (hσ : ∀ᵐ y ∂σ, y ∈ Jplus)
    (g : Jumps F h s Y ν κ R H a) (hb : F.Bounds h s Y K L W H a)
    (hk : 0 < K) (hH : 0 < H) (ha : 0 < a) (hκ : 0 < κ) (hR : 0 < R)
    (hy : MeasurableSet Y) (hv : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < ν Q.labels)
    (hB : 0 ≤ B)
    (hw : ∀ ε ∈ Ioc 0 ε₀, Integrable (w ε) ν ∧ Integrable (fun x => w ε x ^ 2) ν ∧
      (∀ᵐ x ∂ν, 0 < w ε x) ∧
      ∀ᵐ x ∂ν, ∀ Q : ArcCell, Q.closed ⊆ I.closed → x ∈ Q.labels →
        (∫ v in Q.labels, w ε v ^ 2 ∂ν) ≤ B * w ε x ^ 2 * ν.real Q.labels) :
    AtScale τ I.closed Jplus Z ν σ w η (κ/2) ε₀ c
      (max C (1+2*((B+R)*scaleBound H a (κ/2)))) d G.triples := by
  let : MeasurableSpace (F.origins h s d Z Y) := ⊤
  let : MeasurableSingletonClass (F.origins h s d Z Y) := ⟨fun _ => trivial⟩
  have hm := G.movements hd hη hC hs hu hz
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Stopping.measurable_triples G.family (fun j => s j.val.1 j.val.2 / d)
      (measurable_to_countable' G.sets)
  · filter_upwards [hm] with x hx
    refine ⟨(G.family (G.label x)).triples_mass _,?_⟩
    exact hx.mono fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩
  · filter_upwards [hm] with x hx
    refine ⟨?_,G.lower (G.label x)⟩
    have hstable : ∀ᵐ y ∂σ.prod σ, y.1 ∈ Jplus ∧ y.2 ∈ Jplus :=
      (Measure.quasiMeasurePreserving_fst.ae hσ).and (Measure.quasiMeasurePreserving_snd.ae hσ)
    have h₁ := (Measure.quasiMeasurePreserving_fst (ν := σ.prod σ)).ae hx
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := G.triples x)).ae hstable
    filter_upwards [h₁,h₂] with p hp hq
    exact (hp.2.2.2.2.2 _ hq.1 _ hq.2).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hd.1.le)
  · filter_upwards [hm] with x hx
    filter_upwards [hx] with p hp
    exact ⟨hp.2.2.2.1.enlarge hd.1.le (zero_le_one.trans hp.2.2.1) (le_max_left _ _),
      hp.2.2.2.2.1.enlarge hd.1.le zero_le_one (le_max_left _ _)⟩
  intro ε hε E _ hE m hm' μ
  obtain ⟨hw₁,hw₂,hn,hh⟩ := hw ε hε
  have hu' : 0 ≤ ∫ x in E, w ε x ∂ν :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hn.mono fun _ hx => hx.le))
  have hh' : ∀ᵐ x ∂ν, ∀ n, ∀ Q ∈ (F.atBlock n).cells, x ∈ Q.labels →
      (∫ v in Q.labels, w ε v ^ 2 ∂ν) ≤ B * w ε x ^ 2 * ν.real Q.labels := by
    filter_upwards [hh] with x hx
    exact fun n Q hq => hx Q (ArcCell.closed_subset ((F.atBlock n).sub Q hq))
  have hsub (j) (i) : (G.family j).piece i ⊆ j.val.2.labels := by
    rw [G.piece]
    exact i.property.2.1
  obtain ⟨h₁,h₂⟩ := g.images hb hk hH ha hκ hR hd.1 hy hv G.earlier G.sets G.family
    hsub G.mass hw₁ hw₂ hn hB hh' hE hm'
  exact ⟨image_enlarge h₁ hu' (le_max_right _ _),image_enlarge h₂ hu' (le_max_right _ _)⟩

end Flows.Anosov.Records
