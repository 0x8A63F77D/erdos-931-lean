module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue16_0_0 : firstRowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 16) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue16_0_0

theorem firstPortKey16_0_0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey16_0_0

theorem firstPortValue16_0_1 : firstRowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 16) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue16_0_1

theorem firstPortKey16_0_1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey16_0_1

theorem firstPortValue16_0_2 : firstRowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 16) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue16_0_2

theorem firstPortKey16_0_2 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey16_0_2

theorem firstPortValue16_0_3 : firstRowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 16) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue16_0_3

theorem firstPortKey16_0_3 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey16_0_3

theorem firstPortValue16_0_4 : firstRowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 16) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue16_0_4

theorem firstPortKey16_0_4 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey16_0_4

theorem firstPortValue16_0_5 : firstRowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 16) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue16_0_5

theorem firstPortKey16_0_5 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey16_0_5

theorem firstPortValues16Part0 : firstR16Part0.all firstRowOk = true := by
  simp only [firstR16Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue16_0_0, firstPortValue16_0_1, firstPortValue16_0_2, firstPortValue16_0_3, firstPortValue16_0_4, firstPortValue16_0_5]
#print axioms firstPortValues16Part0

theorem firstPortKeys16Part0 : firstR16Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR16Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey16_0_0, firstPortKey16_0_1, firstPortKey16_0_2, firstPortKey16_0_3, firstPortKey16_0_4, firstPortKey16_0_5, True.intro⟩
#print axioms firstPortKeys16Part0

theorem firstPortValues16 : firstR16.all firstRowOk = true := firstPortValues16Part0
#print axioms firstPortValues16

theorem firstPortKeys16 : firstR16.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys16Part0
#print axioms firstPortKeys16

end Conjectures.Erdos.P931.FourThree
