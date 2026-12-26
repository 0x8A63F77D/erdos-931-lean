module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue28_0_0 : case2RowOk ((28,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue28_0_0

theorem case2PortKey28_0_0 : decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey28_0_0

theorem case2PortValue28_0_1 : case2RowOk ((28,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue28_0_1

theorem case2PortKey28_0_1 : decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey28_0_1

theorem case2PortValue28_0_2 : case2RowOk ((28,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue28_0_2

theorem case2PortKey28_0_2 : decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey28_0_2

theorem case2PortValue28_0_3 : case2RowOk ((28,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue28_0_3

theorem case2PortKey28_0_3 : decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey28_0_3

theorem case2PortValue28_0_4 : case2RowOk ((28,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue28_0_4

theorem case2PortKey28_0_4 : decide (((28,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey28_0_4

theorem case2PortValue28_0_5 : case2RowOk ((28,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue28_0_5

theorem case2PortKey28_0_5 : decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey28_0_5

theorem case2PortValue28_0_6 : case2RowOk ((28,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue28_0_6

theorem case2PortKey28_0_6 : decide (((28,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey28_0_6

theorem case2PortValue28_0_7 : case2RowOk ((28,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue28_0_7

theorem case2PortKey28_0_7 : decide (((28,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey28_0_7

theorem case2PortValues28Part0 : case2R28Part0.all case2RowOk = true := by
  simp only [case2R28Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue28_0_0, case2PortValue28_0_1, case2PortValue28_0_2, case2PortValue28_0_3, case2PortValue28_0_4, case2PortValue28_0_5, case2PortValue28_0_6, case2PortValue28_0_7]
#print axioms case2PortValues28Part0

theorem case2PortKeys28Part0 : case2R28Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R28Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey28_0_0, case2PortKey28_0_1, case2PortKey28_0_2, case2PortKey28_0_3, case2PortKey28_0_4, case2PortKey28_0_5, case2PortKey28_0_6, case2PortKey28_0_7, True.intro⟩
#print axioms case2PortKeys28Part0

theorem case2PortValue28_1_0 : case2RowOk ((28,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue28_1_0

theorem case2PortKey28_1_0 : decide (((28,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey28_1_0

theorem case2PortValue28_1_1 : case2RowOk ((28,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry25.1)
    (case2LookupBlock case2BlockCache 28) = 0) = true
  rw [case2PortBLookup25]
  decide +kernel
#print axioms case2PortValue28_1_1

theorem case2PortKey28_1_1 : decide (((28,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey28_1_1

theorem case2PortValues28Part1 : case2R28Part1.all case2RowOk = true := by
  simp only [case2R28Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue28_1_0, case2PortValue28_1_1]
#print axioms case2PortValues28Part1

theorem case2PortKeys28Part1 : case2R28Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R28Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey28_1_0, case2PortKey28_1_1, True.intro⟩
#print axioms case2PortKeys28Part1

theorem case2PortValues28 : case2R28.all case2RowOk = true := by
  simp only [case2R28, List.all_append, Bool.true_and, case2PortValues28Part0, case2PortValues28Part1]
#print axioms case2PortValues28

theorem case2PortKeys28 : case2R28.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R28, List.all_append, Bool.true_and, case2PortKeys28Part0, case2PortKeys28Part1]
#print axioms case2PortKeys28

end Conjectures.Erdos.P931.FourThree
