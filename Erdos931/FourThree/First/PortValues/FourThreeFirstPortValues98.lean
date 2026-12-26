module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue98_0_0 : firstRowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 98) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue98_0_0

theorem firstPortKey98_0_0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey98_0_0

theorem firstPortValue98_0_1 : firstRowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 98) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue98_0_1

theorem firstPortKey98_0_1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey98_0_1

theorem firstPortValue98_0_2 : firstRowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 98) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue98_0_2

theorem firstPortKey98_0_2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey98_0_2

theorem firstPortValue98_0_3 : firstRowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 98) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue98_0_3

theorem firstPortKey98_0_3 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey98_0_3

theorem firstPortValues98Part0 : firstR98Part0.all firstRowOk = true := by
  simp only [firstR98Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue98_0_0, firstPortValue98_0_1, firstPortValue98_0_2, firstPortValue98_0_3]
#print axioms firstPortValues98Part0

theorem firstPortKeys98Part0 : firstR98Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR98Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey98_0_0, firstPortKey98_0_1, firstPortKey98_0_2, firstPortKey98_0_3, True.intro⟩
#print axioms firstPortKeys98Part0

theorem firstPortValues98 : firstR98.all firstRowOk = true := firstPortValues98Part0
#print axioms firstPortValues98

theorem firstPortKeys98 : firstR98.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys98Part0
#print axioms firstPortKeys98

end Conjectures.Erdos.P931.FourThree
