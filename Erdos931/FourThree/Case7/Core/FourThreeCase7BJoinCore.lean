module
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case7AllBCases {P : ℕ → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) :
    ∀ i < 12, P i := by
  intro i hi
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem case7AllBFlatMapNodup {α : Type*} (f : ℕ → List α)
    (hin : ∀ i < 12, (f i).Nodup)
    (hcross : ∀ i j, i < 12 → j < 12 → i < j → List.Disjoint (f i) (f j)) :
    ((List.range 12).flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    exact hin i (List.mem_range.mp hi)
  · have hlt : (List.range 12).Pairwise (fun a b : ℕ => a < b) := by decide
    refine List.Pairwise.imp_of_mem (S := fun a b => List.Disjoint (f a) (f b)) ?_ hlt
    intro i j hi hj hij
    exact hcross i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij

#print axioms case7AllBCases
#print axioms case7AllBFlatMapNodup

end Conjectures.Erdos.P931.FourThree
