import Flows.Billiards3D.Chains.GridRoute
/-! # A large connected family by averaging over ordered endpoints -/
open Finset Relation
namespace Flows.Billiards3D.Section.Polygon.Grid
variable {k : ℕ}

theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = k^4 := by
  simp [Vertex]

/-- A forbidden point on a coordinate line fixes three endpoint coordinates. -/
def endpoints (b : Vertex k) (p : Fin 4 × Vertex k × Fin k) : Vertex k × Vertex k :=
  let i := p.1
  let z := p.2.1
  (fun j => if j ≤ i then z j else b j,
   fun j => if j < i then b j else if j = i then p.2.2 else z j)

def blocked (B : Finset (Vertex k)) :=
  B.biUnion fun b => univ.image (endpoints b)

theorem blocked_card (B : Finset (Vertex k)) :
    (blocked B).card ≤ k^4 * (4*k*B.card) := by
  calc
    _ ≤ ∑ b ∈ B, (univ.image (endpoints b)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ B, (univ : Finset (Fin 4 × Vertex k × Fin k)).card :=
      sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [Fintype.card_prod];ring

theorem not_blocked {B : Finset (Vertex k)} {x y : Vertex k} (h : (x,y) ∉ blocked B) :
    ∀ i n, line x y i n ∉ B := by
  intro i n hin
  apply h
  apply mem_biUnion.mpr
  refine ⟨_,hin,mem_image.mpr ⟨(i, fun j => if j ≤ i then x j else y j, y i),mem_univ _,?_⟩⟩
  apply Prod.ext
  · funext j
    simp only [endpoints,line]
    split_ifs <;> first | rfl | omega
  funext j
  simp only [endpoints,line]
  by_cases e : j = i
  · subst j; simp
  split_ifs <;> first | rfl | omega

theorem average (hk : 0 < k) (B : Finset (Vertex k)) :
    ∃ x : Vertex k, (univ.filter (fun y => (x,y) ∈ blocked B)).card ≤ 4*k*B.card := by
  by_contra! h
  have he : (univ : Finset (Vertex k)).Nonempty := ⟨fun _ => ⟨0,hk⟩,mem_univ _⟩
  apply (blocked_card B).not_gt
  calc
    _ = ∑ _ : Vertex k, 4*k*B.card := by simp
    _ < ∑ x : Vertex k, (univ.filter (fun y => (x,y) ∈ blocked B)).card :=
      sum_lt_sum_of_nonempty he (fun i _ => h i)
    _ = _ := by
      rw [← filter_mem_eq_inter (s:=univ) (t:=blocked B) |>.trans (univ_inter _)]
      simp only [card_filter,Fintype.sum_prod_type,mem_filter,mem_univ,true_and]

theorem giant (hk : 0 < k) (B : Finset (Vertex k)) :
    ∃ S : Finset (Vertex k), S ⊆ Bᶜ ∧ (Sᶜ).card ≤ 4*k*B.card ∧
      ∀ x ∈ S, ∀ y ∈ S, ReflTransGen (fun i j => i ∉ B ∧ j ∉ B ∧ adj i j) x y := by
  obtain ⟨a,ha⟩ := average hk B
  let S := (univ.filter (fun y => (a,y) ∈ blocked B))ᶜ
  have hS (x : Vertex k) (hx : x ∈ S) : x ∉ B ∧ ReflTransGen (step B) a x := by
    apply route
    exact not_blocked (fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨S,fun x hx => mem_compl.mpr (hS x hx).1,by simpa [S] using ha,?_⟩
  intro x hx y hy
  exact (reverse_path (hS x hx).2).trans (hS y hy).2
end Flows.Billiards3D.Section.Polygon.Grid
