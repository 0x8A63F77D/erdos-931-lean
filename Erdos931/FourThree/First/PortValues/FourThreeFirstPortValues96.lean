module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue96_0_0 : firstRowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 96) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue96_0_0

theorem firstPortKey96_0_0 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey96_0_0

theorem firstPortValue96_0_1 : firstRowOk ((96,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 96) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue96_0_1

theorem firstPortKey96_0_1 : decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey96_0_1

theorem firstPortValue96_0_2 : firstRowOk ((96,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 96) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue96_0_2

theorem firstPortKey96_0_2 : decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey96_0_2

theorem firstPortValue96_0_3 : firstRowOk ((96,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry159.1)
    (firstLookupBlock firstBlockCache 96) = 0) = true
  rw [firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue96_0_3

theorem firstPortKey96_0_3 : decide (((96,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey96_0_3

theorem firstPortValue96_0_4 : firstRowOk ((96,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 96) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue96_0_4

theorem firstPortKey96_0_4 : decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey96_0_4

theorem firstPortValue96_0_5 : firstRowOk ((96,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry160.1)
    (firstLookupBlock firstBlockCache 96) = 0) = true
  rw [firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue96_0_5

theorem firstPortKey96_0_5 : decide (((96,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey96_0_5

theorem firstPortValues96Part0 : firstR96Part0.all firstRowOk = true := by
  simp only [firstR96Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue96_0_0, firstPortValue96_0_1, firstPortValue96_0_2, firstPortValue96_0_3, firstPortValue96_0_4, firstPortValue96_0_5]
#print axioms firstPortValues96Part0

theorem firstPortKeys96Part0 : firstR96Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR96Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey96_0_0, firstPortKey96_0_1, firstPortKey96_0_2, firstPortKey96_0_3, firstPortKey96_0_4, firstPortKey96_0_5, True.intro⟩
#print axioms firstPortKeys96Part0

theorem firstPortValues96 : firstR96.all firstRowOk = true := firstPortValues96Part0
#print axioms firstPortValues96

theorem firstPortKeys96 : firstR96.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys96Part0
#print axioms firstPortKeys96

end Conjectures.Erdos.P931.FourThree
