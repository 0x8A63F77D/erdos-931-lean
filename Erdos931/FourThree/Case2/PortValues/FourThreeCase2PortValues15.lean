module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue15_0_0 : case2RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue15_0_0

theorem case2PortKey15_0_0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey15_0_0

theorem case2PortValue15_0_1 : case2RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue15_0_1

theorem case2PortKey15_0_1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey15_0_1

theorem case2PortValue15_0_2 : case2RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue15_0_2

theorem case2PortKey15_0_2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey15_0_2

theorem case2PortValue15_0_3 : case2RowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue15_0_3

theorem case2PortKey15_0_3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey15_0_3

theorem case2PortValue15_0_4 : case2RowOk ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue15_0_4

theorem case2PortKey15_0_4 : decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey15_0_4

theorem case2PortValue15_0_5 : case2RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue15_0_5

theorem case2PortKey15_0_5 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey15_0_5

theorem case2PortValue15_0_6 : case2RowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue15_0_6

theorem case2PortKey15_0_6 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey15_0_6

theorem case2PortValue15_0_7 : case2RowOk ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue15_0_7

theorem case2PortKey15_0_7 : decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey15_0_7

theorem case2PortValues15Part0 : case2R15Part0.all case2RowOk = true := by
  simp only [case2R15Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue15_0_0, case2PortValue15_0_1, case2PortValue15_0_2, case2PortValue15_0_3, case2PortValue15_0_4, case2PortValue15_0_5, case2PortValue15_0_6, case2PortValue15_0_7]
#print axioms case2PortValues15Part0

theorem case2PortKeys15Part0 : case2R15Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey15_0_0, case2PortKey15_0_1, case2PortKey15_0_2, case2PortKey15_0_3, case2PortKey15_0_4, case2PortKey15_0_5, case2PortKey15_0_6, case2PortKey15_0_7, True.intro⟩
#print axioms case2PortKeys15Part0

theorem case2PortValue15_1_0 : case2RowOk ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue15_1_0

theorem case2PortKey15_1_0 : decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey15_1_0

theorem case2PortValue15_1_1 : case2RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue15_1_1

theorem case2PortKey15_1_1 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey15_1_1

theorem case2PortValue15_1_2 : case2RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue15_1_2

theorem case2PortKey15_1_2 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey15_1_2

theorem case2PortValues15Part1 : case2R15Part1.all case2RowOk = true := by
  simp only [case2R15Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue15_1_0, case2PortValue15_1_1, case2PortValue15_1_2]
#print axioms case2PortValues15Part1

theorem case2PortKeys15Part1 : case2R15Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey15_1_0, case2PortKey15_1_1, case2PortKey15_1_2, True.intro⟩
#print axioms case2PortKeys15Part1

theorem case2PortValues15 : case2R15.all case2RowOk = true := by
  simp only [case2R15, List.all_append, Bool.true_and, case2PortValues15Part0, case2PortValues15Part1]
#print axioms case2PortValues15

theorem case2PortKeys15 : case2R15.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15, List.all_append, Bool.true_and, case2PortKeys15Part0, case2PortKeys15Part1]
#print axioms case2PortKeys15

end Conjectures.Erdos.P931.FourThree
