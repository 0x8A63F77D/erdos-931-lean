module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue29_0_0 : case2RowOk ((29,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 29) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue29_0_0

theorem case2PortKey29_0_0 : decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey29_0_0

theorem case2PortValue29_0_1 : case2RowOk ((29,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 29) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue29_0_1

theorem case2PortKey29_0_1 : decide (((29,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey29_0_1

theorem case2PortValue29_0_2 : case2RowOk ((29,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 29) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue29_0_2

theorem case2PortKey29_0_2 : decide (((29,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey29_0_2

theorem case2PortValue29_0_3 : case2RowOk ((29,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 29) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue29_0_3

theorem case2PortKey29_0_3 : decide (((29,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey29_0_3

theorem case2PortValues29Part0 : case2R29Part0.all case2RowOk = true := by
  simp only [case2R29Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue29_0_0, case2PortValue29_0_1, case2PortValue29_0_2, case2PortValue29_0_3]
#print axioms case2PortValues29Part0

theorem case2PortKeys29Part0 : case2R29Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R29Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey29_0_0, case2PortKey29_0_1, case2PortKey29_0_2, case2PortKey29_0_3, True.intro⟩
#print axioms case2PortKeys29Part0

theorem case2PortValues29 : case2R29.all case2RowOk = true := case2PortValues29Part0
#print axioms case2PortValues29

theorem case2PortKeys29 : case2R29.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys29Part0
#print axioms case2PortKeys29

end Conjectures.Erdos.P931.FourThree
