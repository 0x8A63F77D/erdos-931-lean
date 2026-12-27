module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues114 : firstR114.all firstRowOk = true := rfl
#print axioms firstPortValues114

theorem firstPortKeys114 : firstR114.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys114

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues115 : firstR115.all firstRowOk = true := rfl
#print axioms firstPortValues115

theorem firstPortKeys115 : firstR115.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys115

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues116 : firstR116.all firstRowOk = true := rfl
#print axioms firstPortValues116

theorem firstPortKeys116 : firstR116.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys116

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue117_0_0 : firstRowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 117) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue117_0_0

theorem firstPortKey117_0_0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey117_0_0

theorem firstPortValues117Part0 : firstR117Part0.all firstRowOk = true := by
  simp only [firstR117Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue117_0_0]
#print axioms firstPortValues117Part0

theorem firstPortKeys117Part0 : firstR117Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR117Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey117_0_0, True.intro⟩
#print axioms firstPortKeys117Part0

theorem firstPortValues117 : firstR117.all firstRowOk = true := firstPortValues117Part0
#print axioms firstPortValues117

theorem firstPortKeys117 : firstR117.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys117Part0
#print axioms firstPortKeys117

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue118_0_0 : firstRowOk ((118,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 118) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue118_0_0

theorem firstPortKey118_0_0 : decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey118_0_0

theorem firstPortValue118_0_1 : firstRowOk ((118,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 118) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue118_0_1

theorem firstPortKey118_0_1 : decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey118_0_1

theorem firstPortValues118Part0 : firstR118Part0.all firstRowOk = true := by
  simp only [firstR118Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue118_0_0, firstPortValue118_0_1]
#print axioms firstPortValues118Part0

theorem firstPortKeys118Part0 : firstR118Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR118Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey118_0_0, firstPortKey118_0_1, True.intro⟩
#print axioms firstPortKeys118Part0

theorem firstPortValues118 : firstR118.all firstRowOk = true := firstPortValues118Part0
#print axioms firstPortValues118

theorem firstPortKeys118 : firstR118.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys118Part0
#print axioms firstPortKeys118

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues119 : firstR119.all firstRowOk = true := rfl
#print axioms firstPortValues119

theorem firstPortKeys119 : firstR119.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys119

end Conjectures.Erdos.P931.FourThree
