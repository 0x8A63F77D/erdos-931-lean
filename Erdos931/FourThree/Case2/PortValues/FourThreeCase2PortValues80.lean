module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue80_0_0 : case2RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue80_0_0

theorem case2PortKey80_0_0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey80_0_0

theorem case2PortValue80_0_1 : case2RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue80_0_1

theorem case2PortKey80_0_1 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey80_0_1

theorem case2PortValue80_0_2 : case2RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue80_0_2

theorem case2PortKey80_0_2 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey80_0_2

theorem case2PortValue80_0_3 : case2RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue80_0_3

theorem case2PortKey80_0_3 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey80_0_3

theorem case2PortValue80_0_4 : case2RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry157.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue80_0_4

theorem case2PortKey80_0_4 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey80_0_4

theorem case2PortValue80_0_5 : case2RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue80_0_5

theorem case2PortKey80_0_5 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey80_0_5

theorem case2PortValue80_0_6 : case2RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry158.1)
    (case2LookupBlock case2BlockCache 80) = 0) = true
  rw [case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue80_0_6

theorem case2PortKey80_0_6 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey80_0_6

theorem case2PortValues80Part0 : case2R80Part0.all case2RowOk = true := by
  simp only [case2R80Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue80_0_0, case2PortValue80_0_1, case2PortValue80_0_2, case2PortValue80_0_3, case2PortValue80_0_4, case2PortValue80_0_5, case2PortValue80_0_6]
#print axioms case2PortValues80Part0

theorem case2PortKeys80Part0 : case2R80Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R80Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey80_0_0, case2PortKey80_0_1, case2PortKey80_0_2, case2PortKey80_0_3, case2PortKey80_0_4, case2PortKey80_0_5, case2PortKey80_0_6, True.intro⟩
#print axioms case2PortKeys80Part0

theorem case2PortValues80 : case2R80.all case2RowOk = true := case2PortValues80Part0
#print axioms case2PortValues80

theorem case2PortKeys80 : case2R80.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys80Part0
#print axioms case2PortKeys80

end Conjectures.Erdos.P931.FourThree
