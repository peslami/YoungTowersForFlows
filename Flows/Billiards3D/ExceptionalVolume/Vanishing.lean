import Flows.Billiards3D.ExceptionalVolume.BoxLimit
/-! # Actual rescaled rejections disappear at isolated parameters -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

open ChartFlux Metric
local notation "Y" => Plane × Plane
variable {F G : Frame} {y : Y} {r : Bool} {j N n₀ : ℕ} {K β : ℝ}

variable {m : Fin T.k} {V W : Set (Y)} {h ε M : ℝ} {d : Fin 3 → ℤ}

variable {ι : Type*} {v : X} {l : Fin T.k}

theorem persistent_impossible (hT : T.FiniteHorizon) (he : 0 < e)
    (hs : OneSheet T m e D c α K (ε/2) n₀)
    (hv : Region T m F G e n₀ V) (hg : Generic T b v)
    {h : ℕ → ℝ} {I : ℕ → Finset ι} {Q : ℕ → ι → Set (X)}
    (ht : Tendsto h atTop (𝓝[>] 0))
    (hc : ∀ n, Covering T m F G V D c M (h n) (I n) (Q n))
    (hbad : ∀ n, v ∈ rescaledRejection T α K ε N (j,r) l b (h n) (I n) (Q n)) :
    False := by
  let s (n : ℕ) := K*h n*scale α j
  have ht' : Tendsto s atTop (𝓝 0) := by
    have hu := ((ht.mono_right nhdsWithin_le_nhds).const_mul K).mul_const (scale α j)
    simpa only [mul_zero,zero_mul] using hu
  let U (n : ℕ) := exceptional (T.muFlat (offset T)) (I n) (Q n) (earlyBad T α (K*h n) N) (ε/2)
  have hex (n : ℕ) := tested_orbit (b:=b) (i:=l) (s:=s n)
    (U:=undoFlight T r j ⁻¹' U n) hT hg.1 (hbad n)
  choose a ha hu hm using hex
  have htq : Tendsto (fun n => (a n).q 0) atTop (𝓝 (exitLine l b v 0).1) :=
    (((exit_cont l b v).tendsto 0).comp ht').fst_nhds.congr
      (fun n => congrArg Prod.fst (ha n).symm)
  obtain ⟨R,hR⟩ := Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto _ htq)
  have hbound (n : ℕ) : ‖(a n).q 0‖ ≤ R + ‖(a 0).q 0‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm];exact hR n 0) _)
  obtain ⟨x,z,φ,hφ,hx⟩ := contact_subseq hT hbound
  let w (n : ℕ) := (a n).shift (-j)
  have hw (n : ℕ) : (orient (w n) r).atSection 0 ∈ U n := by
    unfold w
    rw [← undo_center hT]
    exact hu n
  choose W coords d hW hY hB hl heq using fun n => recover_box hT (hc n) (hw n)
  obtain ⟨y,hy,ψ,hψ,hy'⟩ := hv.compact.tendsto_subseq (fun n => (hW (φ n)).inside (hY (φ n)))
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hxy := shift_converges (hx.subseq hψ) j
  obtain ⟨d',h₁,h₂⟩ := center_limit (m:=m) (r:=r) (F:=F) (G:=G) (d:=d ∘ σ)
    hxy hy' (fun n => hl (σ n)) (fun n => heq (σ n))
  have hp := (incident_valid (he.trans_le (hv.incidence _ hy)) (hv.regular _ hy) d' r).1
  rw [← h₁] at hp
  have ee (n : ℕ) : (w (σ n)).col j = (a (σ n)).col 0 := by
    simp only [w,Orbit.shift,neg_add_cancel]
  obtain ⟨k,_,_,hk⟩ := marked_window hxy hg (ht'.comp hσ.tendsto_atTop)
    (fun n => (ee n).trans (ha (σ n))) (fun n => by
      change |tanH _ _ ((w (σ n)).col j)| < _ ∧ (w (σ n)).col j ∈ _
      rw [ee]; exact hm (σ n)) hp
  have hthin := hs hv N hxy (hxy.physical_of_sole hk) hy h₁ h₂
  obtain ⟨n,hn⟩ := (((ht.comp hσ.tendsto_atTop).prodMk hy').eventually hthin).exists
  exact (hB (σ n)).not_gt (hn _ (hW (σ n)) (hY (σ n)))

end Flows.Billiards3D.Section.Polygon
end
