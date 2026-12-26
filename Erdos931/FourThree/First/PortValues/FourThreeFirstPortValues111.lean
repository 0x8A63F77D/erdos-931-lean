module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue111_0_0 : firstRowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 111) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue111_0_0

theorem firstPortKey111_0_0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey111_0_0

theorem firstPortValue111_0_1 : firstRowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 111) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue111_0_1

theorem firstPortKey111_0_1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey111_0_1

theorem firstPortValue111_0_2 : firstRowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 111) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue111_0_2

theorem firstPortKey111_0_2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey111_0_2

theorem firstPortValue111_0_3 : firstRowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 111) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue111_0_3

theorem firstPortKey111_0_3 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey111_0_3

theorem firstPortValues111Part0 : firstR111Part0.all firstRowOk = true := by
  simp only [firstR111Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue111_0_0, firstPortValue111_0_1, firstPortValue111_0_2, firstPortValue111_0_3]
#print axioms firstPortValues111Part0

theorem firstPortKeys111Part0 : firstR111Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR111Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey111_0_0, firstPortKey111_0_1, firstPortKey111_0_2, firstPortKey111_0_3, True.intro⟩
#print axioms firstPortKeys111Part0

theorem firstPortValues111 : firstR111.all firstRowOk = true := firstPortValues111Part0
#print axioms firstPortValues111

theorem firstPortKeys111 : firstR111.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys111Part0
#print axioms firstPortKeys111

end Conjectures.Erdos.P931.FourThree
