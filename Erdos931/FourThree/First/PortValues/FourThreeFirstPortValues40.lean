module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue40_0_0 : firstRowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue40_0_0

theorem firstPortKey40_0_0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey40_0_0

theorem firstPortValue40_0_1 : firstRowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue40_0_1

theorem firstPortKey40_0_1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey40_0_1

theorem firstPortValue40_0_2 : firstRowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue40_0_2

theorem firstPortKey40_0_2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey40_0_2

theorem firstPortValue40_0_3 : firstRowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue40_0_3

theorem firstPortKey40_0_3 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey40_0_3

theorem firstPortValues40Part0 : firstR40Part0.all firstRowOk = true := by
  simp only [firstR40Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue40_0_0, firstPortValue40_0_1, firstPortValue40_0_2, firstPortValue40_0_3]
#print axioms firstPortValues40Part0

theorem firstPortKeys40Part0 : firstR40Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR40Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey40_0_0, firstPortKey40_0_1, firstPortKey40_0_2, firstPortKey40_0_3, True.intro⟩
#print axioms firstPortKeys40Part0

theorem firstPortValues40 : firstR40.all firstRowOk = true := firstPortValues40Part0
#print axioms firstPortValues40

theorem firstPortKeys40 : firstR40.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys40Part0
#print axioms firstPortKeys40

end Conjectures.Erdos.P931.FourThree
