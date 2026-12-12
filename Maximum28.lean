import GeoSeventh
import GeoPublic
import RigidOdd

/-!
# The unrestricted maximum at order twenty-eight

Prepared for Patricio Portillo. AI-generated mathematics and Lean proof.
-/

noncomputable section
namespace Multi.Geo
open Piles.Triangle.RealGraph
open scoped Classical

/-- The same arrangement is optimal even among arrangements with
    no restriction on how many lines can meet at a point. -/
theorem maximum_28 :
    (∃ A, Arrangement 28 A ∧ AtMostThree 28 A ∧
      (affineSet 28 A).Finite ∧ (affineSet 28 A).ncard=239) ∧
    (∀ A, Arrangement 28 A →
      (affineSet 28 A).Finite ∧ (affineSet 28 A).ncard ≤ 239) ∧
    proposed 28=238 := by
  obtain ⟨h,c,e,_,d⟩ := explicit_failure
  exact ⟨⟨_,h,c,(order_28 h).1,e⟩,fun _ => order_28,d⟩

/-- The excess over simple arrangements is exactly one. -/
theorem needs_multiple_28 {A : ℕ → Set Pt} (h : Arrangement 28 A)
    (e : (affineSet 28 A).ncard = 239) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ k < 28 ∧ ∃ p, p∈A i ∧ p∈A j ∧ p∈A k := by
  by_contra no
  have a : Piles.Triangle.RealGraph.Arrangement IsAffineLine 28 A := by
    refine ⟨h.support,h.meets,?_⟩
    intro i j k ij jk kn
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨⟨v,u⟩,z⟩
    exact no ⟨i,j,k,ij,jk,kn,p,v,u,z⟩
  have b := (all_affine (by decide : 3≤28) a).2
  change (affineSet 28 A).ncard≤238 at b
  omega

end Multi.Geo
#print axioms Multi.Geo.maximum_28
#print axioms Multi.Geo.needs_multiple_28
