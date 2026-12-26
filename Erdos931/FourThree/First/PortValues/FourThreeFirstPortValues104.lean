module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue104_0_0 : firstRowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 104) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue104_0_0

theorem firstPortKey104_0_0 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey104_0_0

theorem firstPortValue104_0_1 : firstRowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 104) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue104_0_1

theorem firstPortKey104_0_1 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey104_0_1

theorem firstPortValue104_0_2 : firstRowOk ((104,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 104) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue104_0_2

theorem firstPortKey104_0_2 : decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey104_0_2

theorem firstPortValue104_0_3 : firstRowOk ((104,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry159.1)
    (firstLookupBlock firstBlockCache 104) = 0) = true
  rw [firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue104_0_3

theorem firstPortKey104_0_3 : decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey104_0_3

theorem firstPortValue104_0_4 : firstRowOk ((104,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 104) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue104_0_4

theorem firstPortKey104_0_4 : decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey104_0_4

theorem firstPortValue104_0_5 : firstRowOk ((104,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry160.1)
    (firstLookupBlock firstBlockCache 104) = 0) = true
  rw [firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue104_0_5

theorem firstPortKey104_0_5 : decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey104_0_5

theorem firstPortValues104Part0 : firstR104Part0.all firstRowOk = true := by
  simp only [firstR104Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue104_0_0, firstPortValue104_0_1, firstPortValue104_0_2, firstPortValue104_0_3, firstPortValue104_0_4, firstPortValue104_0_5]
#print axioms firstPortValues104Part0

theorem firstPortKeys104Part0 : firstR104Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR104Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey104_0_0, firstPortKey104_0_1, firstPortKey104_0_2, firstPortKey104_0_3, firstPortKey104_0_4, firstPortKey104_0_5, True.intro⟩
#print axioms firstPortKeys104Part0

theorem firstPortValues104 : firstR104.all firstRowOk = true := firstPortValues104Part0
#print axioms firstPortValues104

theorem firstPortKeys104 : firstR104.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys104Part0
#print axioms firstPortKeys104

end Conjectures.Erdos.P931.FourThree
