module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue105_0_0 : case2RowOk ((105,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 105) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue105_0_0

theorem case2PortKey105_0_0 : decide (((105,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey105_0_0

theorem case2PortValue105_0_1 : case2RowOk ((105,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 105) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue105_0_1

theorem case2PortKey105_0_1 : decide (((105,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey105_0_1

theorem case2PortValue105_0_2 : case2RowOk ((105,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 105) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue105_0_2

theorem case2PortKey105_0_2 : decide (((105,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey105_0_2

theorem case2PortValue105_0_3 : case2RowOk ((105,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 105) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue105_0_3

theorem case2PortKey105_0_3 : decide (((105,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey105_0_3

theorem case2PortValues105Part0 : case2R105Part0.all case2RowOk = true := by
  simp only [case2R105Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue105_0_0, case2PortValue105_0_1, case2PortValue105_0_2, case2PortValue105_0_3]
#print axioms case2PortValues105Part0

theorem case2PortKeys105Part0 : case2R105Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R105Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey105_0_0, case2PortKey105_0_1, case2PortKey105_0_2, case2PortKey105_0_3, True.intro⟩
#print axioms case2PortKeys105Part0

theorem case2PortValues105 : case2R105.all case2RowOk = true := case2PortValues105Part0
#print axioms case2PortValues105

theorem case2PortKeys105 : case2R105.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys105Part0
#print axioms case2PortKeys105

end Conjectures.Erdos.P931.FourThree
