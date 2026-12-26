module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue72_0_0 : case2RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue72_0_0

theorem case2PortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey72_0_0

theorem case2PortValue72_0_1 : case2RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue72_0_1

theorem case2PortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey72_0_1

theorem case2PortValue72_0_2 : case2RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue72_0_2

theorem case2PortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey72_0_2

theorem case2PortValue72_0_3 : case2RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue72_0_3

theorem case2PortKey72_0_3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey72_0_3

theorem case2PortValue72_0_4 : case2RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue72_0_4

theorem case2PortKey72_0_4 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey72_0_4

theorem case2PortValue72_0_5 : case2RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue72_0_5

theorem case2PortKey72_0_5 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey72_0_5

theorem case2PortValue72_0_6 : case2RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue72_0_6

theorem case2PortKey72_0_6 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey72_0_6

theorem case2PortValue72_0_7 : case2RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue72_0_7

theorem case2PortKey72_0_7 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey72_0_7

theorem case2PortValues72Part0 : case2R72Part0.all case2RowOk = true := by
  simp only [case2R72Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue72_0_0, case2PortValue72_0_1, case2PortValue72_0_2, case2PortValue72_0_3, case2PortValue72_0_4, case2PortValue72_0_5, case2PortValue72_0_6, case2PortValue72_0_7]
#print axioms case2PortValues72Part0

theorem case2PortKeys72Part0 : case2R72Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey72_0_0, case2PortKey72_0_1, case2PortKey72_0_2, case2PortKey72_0_3, case2PortKey72_0_4, case2PortKey72_0_5, case2PortKey72_0_6, case2PortKey72_0_7, True.intro⟩
#print axioms case2PortKeys72Part0

theorem case2PortValue72_1_0 : case2RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue72_1_0

theorem case2PortKey72_1_0 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey72_1_0

theorem case2PortValue72_1_1 : case2RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry157.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue72_1_1

theorem case2PortKey72_1_1 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey72_1_1

theorem case2PortValue72_1_2 : case2RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue72_1_2

theorem case2PortKey72_1_2 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey72_1_2

theorem case2PortValue72_1_3 : case2RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry158.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue72_1_3

theorem case2PortKey72_1_3 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey72_1_3

theorem case2PortValues72Part1 : case2R72Part1.all case2RowOk = true := by
  simp only [case2R72Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue72_1_0, case2PortValue72_1_1, case2PortValue72_1_2, case2PortValue72_1_3]
#print axioms case2PortValues72Part1

theorem case2PortKeys72Part1 : case2R72Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey72_1_0, case2PortKey72_1_1, case2PortKey72_1_2, case2PortKey72_1_3, True.intro⟩
#print axioms case2PortKeys72Part1

theorem case2PortValues72 : case2R72.all case2RowOk = true := by
  simp only [case2R72, List.all_append, Bool.true_and, case2PortValues72Part0, case2PortValues72Part1]
#print axioms case2PortValues72

theorem case2PortKeys72 : case2R72.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72, List.all_append, Bool.true_and, case2PortKeys72Part0, case2PortKeys72Part1]
#print axioms case2PortKeys72

end Conjectures.Erdos.P931.FourThree
