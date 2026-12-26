module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue48_0_0 : firstRowOk ((48,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 48) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue48_0_0

theorem firstPortKey48_0_0 : decide (((48,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey48_0_0

theorem firstPortValue48_0_1 : firstRowOk ((48,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 48) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue48_0_1

theorem firstPortKey48_0_1 : decide (((48,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey48_0_1

theorem firstPortValue48_0_2 : firstRowOk ((48,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 48) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue48_0_2

theorem firstPortKey48_0_2 : decide (((48,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey48_0_2

theorem firstPortValue48_0_3 : firstRowOk ((48,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 48) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue48_0_3

theorem firstPortKey48_0_3 : decide (((48,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey48_0_3

theorem firstPortValues48Part0 : firstR48Part0.all firstRowOk = true := by
  simp only [firstR48Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue48_0_0, firstPortValue48_0_1, firstPortValue48_0_2, firstPortValue48_0_3]
#print axioms firstPortValues48Part0

theorem firstPortKeys48Part0 : firstR48Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR48Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey48_0_0, firstPortKey48_0_1, firstPortKey48_0_2, firstPortKey48_0_3, True.intro⟩
#print axioms firstPortKeys48Part0

theorem firstPortValues48 : firstR48.all firstRowOk = true := firstPortValues48Part0
#print axioms firstPortValues48

theorem firstPortKeys48 : firstR48.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys48Part0
#print axioms firstPortKeys48

end Conjectures.Erdos.P931.FourThree
