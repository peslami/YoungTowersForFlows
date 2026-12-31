import Flows.Billiards3D.Landing.FrontCost
import Flows.Billiards3D.Rotation.RotationSelection
import Flows.Billiards3D.Landing.DiskSumDecay

/-! # From approximation on recent fronts to uniform late observations -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion
variable {T : Table} {P : Params} {A B L h ε U V K : ℝ}

/-- Summing over the recent fronts.
The only mixing input at this stage is the correlation estimate for
volume. All weights are pulled back using their own elapsed times. -/
theorem Reduction.late (hr : Reduction T P A B)
    (ha : T.Adm P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : P.νs P.a * L + T.Ccurv P.toTableConst P.b ≤ L)
    (hT : T.FiniteHorizon) (hm : T.Mixing)
    (hh : 0 ≤ h) (he : 0 < ε) (he' : ε ≤ 1) (hu : 0 ≤ U) (hv : 0 ≤ V) (hk : 0 ≤ K)
    (hd : ∀ ℓ : StdPair, Recent T P ℓ → Lip L ℓ →
      ∀ f : E3 × E3 → ℝ, HolderControl (fun x : ℓ.leaf => f x) P.γ (pullBound P 1) →
        DiskApprox hT P ℓ f h ε U V K) :
    ∃ C > 0, Late hT P L C := by
  obtain ⟨M,d,hM,hd',hc,_⟩ := Section.volume_mixing_of_collision_mixing hT hm 1 1 one_pos le_rfl one_pos le_rfl
  obtain ⟨C,hC,ht⟩ := disk_decay hT P hM hd' hc he he' hu hv hk (add_nonneg hA hh)
  have hle : C ≤ C*(1+B) := le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hB)
  refine ⟨_,hC.trans_le hle,?_⟩
  intro ℓ hs hl f hf δ hδ hδ' J g hj t htime
  obtain ⟨G,s,hg,hp,hw,hq,hb'⟩ := hr.regular ha hL hb ℓ hs hl
  have hn := log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ') : 1 ≤ 1/δ)
  have ht' := (add_le_add (mul_le_mul_of_nonneg_right hle hn) hle).trans htime
  have htest (i : G.ι) : TestBound hT (G.pair i).meas (observeAt hT (t-s i))
      (fun x => f (act T (-s i) x)) (C*δ^P.γ*(1+(G.pair i).bdry)) := by
    rw [mul_right_comm]
    exact ht _ _ h _ (hp i).1.heir.std.isGen.toIsGenStdPair.bdry_nonneg
      (hq i).1.1 (add_le_add_left (hq i).1.2 h)
      (hd _ (hp i).1 (hp i).2 _ ((hq i).2.pull_holder ha hs hf)) δ hδ hδ' t ht'
  exact (hw.bound ha hs hg (fun i => (hp i).1.heir) (fun i => (hq i).2) hf hB
    (by positivity) hb' htest J g hj).trans_eq (by ring)

end Flows.Billiards3D.Front.Rotation
