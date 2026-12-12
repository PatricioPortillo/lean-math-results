import GeoExtract
import TernThirds

/-!
# The one-third bound for arbitrary affine arrangements

Prepared for Patricio Portillo. AI-generated mathematics and Lean proof.
-/

noncomputable section
namespace Multi.Geo
open Piles.Triangle.RealGraph
open scoped Classical

/-- The even-order loss applies to arbitrary intersection multiplicities. -/
theorem thirds {n : ℕ} {A : ℕ → Set Pt}
    (hn : 4≤n) (he : n%2=0) (h : Arrangement n A) :
    (affineSet n A).Finite ∧ 9*(affineSet n A).ncard + n ≤ 3*(n*(n-2)) := by
  obtain ⟨fin,m,T,L,S,_,nd,ok,e⟩ := extract (show 3≤n by omega) h
  exact ⟨fin,e ▸ Multi.thirds S nd ok hn he⟩

/-- The one-third bound rules out violations below 22 except possibly at order 18. -/
theorem small_except_eighteen {n : ℕ} {A : ℕ → Set Pt}
    (hn : 4≤n) (he : n%2=0) (hl : n<22) (h : Arrangement n A) (ne : n≠18) :
    (affineSet n A).ncard ≤ n*(n-2)/3-n/6 := by
  have v := (thirds hn he h).2
  have i : n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=12 ∨ n=14 ∨ n=16 ∨ n=20 := by omega
  rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end Multi.Geo
#print axioms Multi.Geo.thirds
#print axioms Multi.Geo.small_except_eighteen

