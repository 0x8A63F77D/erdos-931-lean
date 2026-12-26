module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue28_0_0 : firstRowOk ((28,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue28_0_0

theorem firstPortKey28_0_0 : decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey28_0_0

theorem firstPortValue28_0_1 : firstRowOk ((28,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue28_0_1

theorem firstPortKey28_0_1 : decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey28_0_1

theorem firstPortValue28_0_2 : firstRowOk ((28,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue28_0_2

theorem firstPortKey28_0_2 : decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey28_0_2

theorem firstPortValue28_0_3 : firstRowOk ((28,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue28_0_3

theorem firstPortKey28_0_3 : decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey28_0_3

theorem firstPortValue28_0_4 : firstRowOk ((28,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue28_0_4

theorem firstPortKey28_0_4 : decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey28_0_4

theorem firstPortValue28_0_5 : firstRowOk ((28,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
#print axioms firstPortValue28_0_5

theorem firstPortKey28_0_5 : decide (((28,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey28_0_5

theorem firstPortValues28Part0 : firstR28Part0.all firstRowOk = true := by
  simp only [firstR28Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue28_0_0, firstPortValue28_0_1, firstPortValue28_0_2, firstPortValue28_0_3, firstPortValue28_0_4, firstPortValue28_0_5]
#print axioms firstPortValues28Part0

theorem firstPortKeys28Part0 : firstR28Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR28Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey28_0_0, firstPortKey28_0_1, firstPortKey28_0_2, firstPortKey28_0_3, firstPortKey28_0_4, firstPortKey28_0_5, True.intro⟩
#print axioms firstPortKeys28Part0

theorem firstPortValues28 : firstR28.all firstRowOk = true := firstPortValues28Part0
#print axioms firstPortValues28

theorem firstPortKeys28 : firstR28.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys28Part0
#print axioms firstPortKeys28

end Conjectures.Erdos.P931.FourThree
