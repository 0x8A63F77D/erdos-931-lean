module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue7_0_0 : case2RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue7_0_0

theorem case2PortKey7_0_0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey7_0_0

theorem case2PortValue7_0_1 : case2RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue7_0_1

theorem case2PortKey7_0_1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey7_0_1

theorem case2PortValue7_0_2 : case2RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue7_0_2

theorem case2PortKey7_0_2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey7_0_2

theorem case2PortValue7_0_3 : case2RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue7_0_3

theorem case2PortKey7_0_3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey7_0_3

theorem case2PortValue7_0_4 : case2RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue7_0_4

theorem case2PortKey7_0_4 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey7_0_4

theorem case2PortValue7_0_5 : case2RowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry5.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup5]
  decide +kernel
#print axioms case2PortValue7_0_5

theorem case2PortKey7_0_5 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey7_0_5

theorem case2PortValue7_0_6 : case2RowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry6.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup6]
  decide +kernel
#print axioms case2PortValue7_0_6

theorem case2PortKey7_0_6 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey7_0_6

theorem case2PortValue7_0_7 : case2RowOk ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry7.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup7]
  decide +kernel
#print axioms case2PortValue7_0_7

theorem case2PortKey7_0_7 : decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem7)
#print axioms case2PortKey7_0_7

theorem case2PortValues7Part0 : case2R7Part0.all case2RowOk = true := by
  simp only [case2R7Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_0_0, case2PortValue7_0_1, case2PortValue7_0_2, case2PortValue7_0_3, case2PortValue7_0_4, case2PortValue7_0_5, case2PortValue7_0_6, case2PortValue7_0_7]
#print axioms case2PortValues7Part0

theorem case2PortKeys7Part0 : case2R7Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_0_0, case2PortKey7_0_1, case2PortKey7_0_2, case2PortKey7_0_3, case2PortKey7_0_4, case2PortKey7_0_5, case2PortKey7_0_6, case2PortKey7_0_7, True.intro⟩
#print axioms case2PortKeys7Part0

theorem case2PortValue7_1_0 : case2RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue7_1_0

theorem case2PortKey7_1_0 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey7_1_0

theorem case2PortValue7_1_1 : case2RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue7_1_1

theorem case2PortKey7_1_1 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey7_1_1

theorem case2PortValue7_1_2 : case2RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue7_1_2

theorem case2PortKey7_1_2 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey7_1_2

theorem case2PortValue7_1_3 : case2RowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry12.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup12]
  decide +kernel
#print axioms case2PortValue7_1_3

theorem case2PortKey7_1_3 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey7_1_3

theorem case2PortValue7_1_4 : case2RowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry13.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup13]
  decide +kernel
#print axioms case2PortValue7_1_4

theorem case2PortKey7_1_4 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey7_1_4

theorem case2PortValue7_1_5 : case2RowOk ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry14.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup14]
  decide +kernel
#print axioms case2PortValue7_1_5

theorem case2PortKey7_1_5 : decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem14)
#print axioms case2PortKey7_1_5

theorem case2PortValue7_1_6 : case2RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue7_1_6

theorem case2PortKey7_1_6 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey7_1_6

theorem case2PortValue7_1_7 : case2RowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry17.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup17]
  decide +kernel
#print axioms case2PortValue7_1_7

theorem case2PortKey7_1_7 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey7_1_7

theorem case2PortValues7Part1 : case2R7Part1.all case2RowOk = true := by
  simp only [case2R7Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_1_0, case2PortValue7_1_1, case2PortValue7_1_2, case2PortValue7_1_3, case2PortValue7_1_4, case2PortValue7_1_5, case2PortValue7_1_6, case2PortValue7_1_7]
#print axioms case2PortValues7Part1

theorem case2PortKeys7Part1 : case2R7Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_1_0, case2PortKey7_1_1, case2PortKey7_1_2, case2PortKey7_1_3, case2PortKey7_1_4, case2PortKey7_1_5, case2PortKey7_1_6, case2PortKey7_1_7, True.intro⟩
#print axioms case2PortKeys7Part1

theorem case2PortValue7_2_0 : case2RowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry18.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup18]
  decide +kernel
#print axioms case2PortValue7_2_0

theorem case2PortKey7_2_0 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey7_2_0

theorem case2PortValue7_2_1 : case2RowOk ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry19.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup19]
  decide +kernel
#print axioms case2PortValue7_2_1

theorem case2PortKey7_2_1 : decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem19)
#print axioms case2PortKey7_2_1

theorem case2PortValue7_2_2 : case2RowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry21.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup21]
  decide +kernel
#print axioms case2PortValue7_2_2

theorem case2PortKey7_2_2 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey7_2_2

theorem case2PortValue7_2_3 : case2RowOk ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry22.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup22]
  decide +kernel
#print axioms case2PortValue7_2_3

theorem case2PortKey7_2_3 : decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem22)
#print axioms case2PortKey7_2_3

theorem case2PortValue7_2_4 : case2RowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry25.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup25]
  decide +kernel
#print axioms case2PortValue7_2_4

theorem case2PortKey7_2_4 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey7_2_4

theorem case2PortValue7_2_5 : case2RowOk ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry26.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup26]
  decide +kernel
#print axioms case2PortValue7_2_5

theorem case2PortKey7_2_5 : decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey7_2_5

theorem case2PortValue7_2_6 : case2RowOk ((7,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry27.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup27]
  decide +kernel
#print axioms case2PortValue7_2_6

theorem case2PortKey7_2_6 : decide (((7,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem27)
#print axioms case2PortKey7_2_6

theorem case2PortValue7_2_7 : case2RowOk ((7,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry28.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup28]
  decide +kernel
#print axioms case2PortValue7_2_7

theorem case2PortKey7_2_7 : decide (((7,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem28)
#print axioms case2PortKey7_2_7

theorem case2PortValues7Part2 : case2R7Part2.all case2RowOk = true := by
  simp only [case2R7Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_2_0, case2PortValue7_2_1, case2PortValue7_2_2, case2PortValue7_2_3, case2PortValue7_2_4, case2PortValue7_2_5, case2PortValue7_2_6, case2PortValue7_2_7]
#print axioms case2PortValues7Part2

theorem case2PortKeys7Part2 : case2R7Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_2_0, case2PortKey7_2_1, case2PortKey7_2_2, case2PortKey7_2_3, case2PortKey7_2_4, case2PortKey7_2_5, case2PortKey7_2_6, case2PortKey7_2_7, True.intro⟩
#print axioms case2PortKeys7Part2

theorem case2PortValue7_3_0 : case2RowOk ((7,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry30.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup30]
  decide +kernel
#print axioms case2PortValue7_3_0

theorem case2PortKey7_3_0 : decide (((7,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem30)
#print axioms case2PortKey7_3_0

theorem case2PortValue7_3_1 : case2RowOk ((7,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry31.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup31]
  decide +kernel
#print axioms case2PortValue7_3_1

theorem case2PortKey7_3_1 : decide (((7,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem31)
#print axioms case2PortKey7_3_1

theorem case2PortValue7_3_2 : case2RowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry35.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup35]
  decide +kernel
#print axioms case2PortValue7_3_2

theorem case2PortKey7_3_2 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey7_3_2

theorem case2PortValue7_3_3 : case2RowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry36.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup36]
  decide +kernel
#print axioms case2PortValue7_3_3

theorem case2PortKey7_3_3 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey7_3_3

theorem case2PortValue7_3_4 : case2RowOk ((7,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry37.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup37]
  decide +kernel
#print axioms case2PortValue7_3_4

theorem case2PortKey7_3_4 : decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem37)
#print axioms case2PortKey7_3_4

theorem case2PortValue7_3_5 : case2RowOk ((7,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry38.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup38]
  decide +kernel
#print axioms case2PortValue7_3_5

theorem case2PortKey7_3_5 : decide (((7,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem38)
#print axioms case2PortKey7_3_5

theorem case2PortValue7_3_6 : case2RowOk ((7,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry41.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup41]
  decide +kernel
#print axioms case2PortValue7_3_6

theorem case2PortKey7_3_6 : decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem41)
#print axioms case2PortKey7_3_6

theorem case2PortValue7_3_7 : case2RowOk ((7,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry42.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup42]
  decide +kernel
#print axioms case2PortValue7_3_7

theorem case2PortKey7_3_7 : decide (((7,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem42)
#print axioms case2PortKey7_3_7

theorem case2PortValues7Part3 : case2R7Part3.all case2RowOk = true := by
  simp only [case2R7Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_3_0, case2PortValue7_3_1, case2PortValue7_3_2, case2PortValue7_3_3, case2PortValue7_3_4, case2PortValue7_3_5, case2PortValue7_3_6, case2PortValue7_3_7]
#print axioms case2PortValues7Part3

theorem case2PortKeys7Part3 : case2R7Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_3_0, case2PortKey7_3_1, case2PortKey7_3_2, case2PortKey7_3_3, case2PortKey7_3_4, case2PortKey7_3_5, case2PortKey7_3_6, case2PortKey7_3_7, True.intro⟩
#print axioms case2PortKeys7Part3

theorem case2PortValue7_4_0 : case2RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue7_4_0

theorem case2PortKey7_4_0 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey7_4_0

theorem case2PortValue7_4_1 : case2RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 7) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue7_4_1

theorem case2PortKey7_4_1 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey7_4_1

theorem case2PortValues7Part4 : case2R7Part4.all case2RowOk = true := by
  simp only [case2R7Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_4_0, case2PortValue7_4_1]
#print axioms case2PortValues7Part4

theorem case2PortKeys7Part4 : case2R7Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_4_0, case2PortKey7_4_1, True.intro⟩
#print axioms case2PortKeys7Part4

theorem case2PortValues7 : case2R7.all case2RowOk = true := by
  simp only [case2R7, List.all_append, Bool.true_and, case2PortValues7Part0, case2PortValues7Part1, case2PortValues7Part2, case2PortValues7Part3, case2PortValues7Part4]
#print axioms case2PortValues7

theorem case2PortKeys7 : case2R7.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7, List.all_append, Bool.true_and, case2PortKeys7Part0, case2PortKeys7Part1, case2PortKeys7Part2, case2PortKeys7Part3, case2PortKeys7Part4]
#print axioms case2PortKeys7

end Conjectures.Erdos.P931.FourThree
