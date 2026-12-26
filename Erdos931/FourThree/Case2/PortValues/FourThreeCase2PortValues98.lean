module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue98_0_0 : case2RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue98_0_0

theorem case2PortKey98_0_0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey98_0_0

theorem case2PortValue98_0_1 : case2RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue98_0_1

theorem case2PortKey98_0_1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey98_0_1

theorem case2PortValue98_0_2 : case2RowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue98_0_2

theorem case2PortKey98_0_2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey98_0_2

theorem case2PortValue98_0_3 : case2RowOk ((98,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue98_0_3

theorem case2PortKey98_0_3 : decide (((98,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey98_0_3

theorem case2PortValue98_0_4 : case2RowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue98_0_4

theorem case2PortKey98_0_4 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey98_0_4

theorem case2PortValue98_0_5 : case2RowOk ((98,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue98_0_5

theorem case2PortKey98_0_5 : decide (((98,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey98_0_5

theorem case2PortValues98Part0 : case2R98Part0.all case2RowOk = true := by
  simp only [case2R98Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue98_0_0, case2PortValue98_0_1, case2PortValue98_0_2, case2PortValue98_0_3, case2PortValue98_0_4, case2PortValue98_0_5]
#print axioms case2PortValues98Part0

theorem case2PortKeys98Part0 : case2R98Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R98Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey98_0_0, case2PortKey98_0_1, case2PortKey98_0_2, case2PortKey98_0_3, case2PortKey98_0_4, case2PortKey98_0_5, True.intro⟩
#print axioms case2PortKeys98Part0

theorem case2PortValues98 : case2R98.all case2RowOk = true := case2PortValues98Part0
#print axioms case2PortValues98

theorem case2PortKeys98 : case2R98.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys98Part0
#print axioms case2PortKeys98

end Conjectures.Erdos.P931.FourThree
