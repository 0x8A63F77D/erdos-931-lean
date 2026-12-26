module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue0_0_0 : case2RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue0_0_0

theorem case2PortKey0_0_0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey0_0_0

theorem case2PortValue0_0_1 : case2RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue0_0_1

theorem case2PortKey0_0_1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey0_0_1

theorem case2PortValue0_0_2 : case2RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue0_0_2

theorem case2PortKey0_0_2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey0_0_2

theorem case2PortValue0_0_3 : case2RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue0_0_3

theorem case2PortKey0_0_3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey0_0_3

theorem case2PortValue0_0_4 : case2RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue0_0_4

theorem case2PortKey0_0_4 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey0_0_4

theorem case2PortValue0_0_5 : case2RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry5.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup5]
  decide +kernel
#print axioms case2PortValue0_0_5

theorem case2PortKey0_0_5 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey0_0_5

theorem case2PortValue0_0_6 : case2RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry6.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup6]
  decide +kernel
#print axioms case2PortValue0_0_6

theorem case2PortKey0_0_6 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey0_0_6

theorem case2PortValue0_0_7 : case2RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry7.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup7]
  decide +kernel
#print axioms case2PortValue0_0_7

theorem case2PortKey0_0_7 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem7)
#print axioms case2PortKey0_0_7

theorem case2PortValues0Part0 : case2R0Part0.all case2RowOk = true := by
  simp only [case2R0Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_0_0, case2PortValue0_0_1, case2PortValue0_0_2, case2PortValue0_0_3, case2PortValue0_0_4, case2PortValue0_0_5, case2PortValue0_0_6, case2PortValue0_0_7]
#print axioms case2PortValues0Part0

theorem case2PortKeys0Part0 : case2R0Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_0_0, case2PortKey0_0_1, case2PortKey0_0_2, case2PortKey0_0_3, case2PortKey0_0_4, case2PortKey0_0_5, case2PortKey0_0_6, case2PortKey0_0_7, True.intro⟩
#print axioms case2PortKeys0Part0

theorem case2PortValue0_1_0 : case2RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry8.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup8]
  decide +kernel
#print axioms case2PortValue0_1_0

theorem case2PortKey0_1_0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem8)
#print axioms case2PortKey0_1_0

theorem case2PortValue0_1_1 : case2RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue0_1_1

theorem case2PortKey0_1_1 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey0_1_1

theorem case2PortValue0_1_2 : case2RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue0_1_2

theorem case2PortKey0_1_2 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey0_1_2

theorem case2PortValue0_1_3 : case2RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue0_1_3

theorem case2PortKey0_1_3 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey0_1_3

theorem case2PortValue0_1_4 : case2RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry12.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup12]
  decide +kernel
#print axioms case2PortValue0_1_4

theorem case2PortKey0_1_4 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey0_1_4

theorem case2PortValue0_1_5 : case2RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry13.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup13]
  decide +kernel
#print axioms case2PortValue0_1_5

theorem case2PortKey0_1_5 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey0_1_5

theorem case2PortValue0_1_6 : case2RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry14.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup14]
  decide +kernel
#print axioms case2PortValue0_1_6

theorem case2PortKey0_1_6 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem14)
#print axioms case2PortKey0_1_6

theorem case2PortValue0_1_7 : case2RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry15.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup15]
  decide +kernel
#print axioms case2PortValue0_1_7

theorem case2PortKey0_1_7 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem15)
#print axioms case2PortKey0_1_7

theorem case2PortValues0Part1 : case2R0Part1.all case2RowOk = true := by
  simp only [case2R0Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_1_0, case2PortValue0_1_1, case2PortValue0_1_2, case2PortValue0_1_3, case2PortValue0_1_4, case2PortValue0_1_5, case2PortValue0_1_6, case2PortValue0_1_7]
#print axioms case2PortValues0Part1

theorem case2PortKeys0Part1 : case2R0Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_1_0, case2PortKey0_1_1, case2PortKey0_1_2, case2PortKey0_1_3, case2PortKey0_1_4, case2PortKey0_1_5, case2PortKey0_1_6, case2PortKey0_1_7, True.intro⟩
#print axioms case2PortKeys0Part1

theorem case2PortValue0_2_0 : case2RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue0_2_0

theorem case2PortKey0_2_0 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey0_2_0

theorem case2PortValue0_2_1 : case2RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry17.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup17]
  decide +kernel
#print axioms case2PortValue0_2_1

theorem case2PortKey0_2_1 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey0_2_1

theorem case2PortValue0_2_2 : case2RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry18.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup18]
  decide +kernel
#print axioms case2PortValue0_2_2

theorem case2PortKey0_2_2 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey0_2_2

theorem case2PortValue0_2_3 : case2RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry19.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup19]
  decide +kernel
#print axioms case2PortValue0_2_3

theorem case2PortKey0_2_3 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem19)
#print axioms case2PortKey0_2_3

theorem case2PortValue0_2_4 : case2RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry20.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup20]
  decide +kernel
#print axioms case2PortValue0_2_4

theorem case2PortKey0_2_4 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem20)
#print axioms case2PortKey0_2_4

theorem case2PortValue0_2_5 : case2RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry21.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup21]
  decide +kernel
#print axioms case2PortValue0_2_5

theorem case2PortKey0_2_5 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey0_2_5

theorem case2PortValue0_2_6 : case2RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry22.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup22]
  decide +kernel
#print axioms case2PortValue0_2_6

theorem case2PortKey0_2_6 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem22)
#print axioms case2PortKey0_2_6

theorem case2PortValue0_2_7 : case2RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry23.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup23]
  decide +kernel
#print axioms case2PortValue0_2_7

theorem case2PortKey0_2_7 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem23)
#print axioms case2PortKey0_2_7

theorem case2PortValues0Part2 : case2R0Part2.all case2RowOk = true := by
  simp only [case2R0Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_2_0, case2PortValue0_2_1, case2PortValue0_2_2, case2PortValue0_2_3, case2PortValue0_2_4, case2PortValue0_2_5, case2PortValue0_2_6, case2PortValue0_2_7]
#print axioms case2PortValues0Part2

theorem case2PortKeys0Part2 : case2R0Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_2_0, case2PortKey0_2_1, case2PortKey0_2_2, case2PortKey0_2_3, case2PortKey0_2_4, case2PortKey0_2_5, case2PortKey0_2_6, case2PortKey0_2_7, True.intro⟩
#print axioms case2PortKeys0Part2

theorem case2PortValue0_3_0 : case2RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry24.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup24]
  decide +kernel
#print axioms case2PortValue0_3_0

theorem case2PortKey0_3_0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem24)
#print axioms case2PortKey0_3_0

theorem case2PortValue0_3_1 : case2RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry25.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup25]
  decide +kernel
#print axioms case2PortValue0_3_1

theorem case2PortKey0_3_1 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey0_3_1

theorem case2PortValue0_3_2 : case2RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry26.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup26]
  decide +kernel
#print axioms case2PortValue0_3_2

theorem case2PortKey0_3_2 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey0_3_2

theorem case2PortValue0_3_3 : case2RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry27.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup27]
  decide +kernel
#print axioms case2PortValue0_3_3

theorem case2PortKey0_3_3 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem27)
#print axioms case2PortKey0_3_3

theorem case2PortValue0_3_4 : case2RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry28.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup28]
  decide +kernel
#print axioms case2PortValue0_3_4

theorem case2PortKey0_3_4 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem28)
#print axioms case2PortKey0_3_4

theorem case2PortValue0_3_5 : case2RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry29.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup29]
  decide +kernel
#print axioms case2PortValue0_3_5

theorem case2PortKey0_3_5 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem29)
#print axioms case2PortKey0_3_5

theorem case2PortValue0_3_6 : case2RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry30.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup30]
  decide +kernel
#print axioms case2PortValue0_3_6

theorem case2PortKey0_3_6 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem30)
#print axioms case2PortKey0_3_6

theorem case2PortValue0_3_7 : case2RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry31.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup31]
  decide +kernel
#print axioms case2PortValue0_3_7

theorem case2PortKey0_3_7 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem31)
#print axioms case2PortKey0_3_7

theorem case2PortValues0Part3 : case2R0Part3.all case2RowOk = true := by
  simp only [case2R0Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_3_0, case2PortValue0_3_1, case2PortValue0_3_2, case2PortValue0_3_3, case2PortValue0_3_4, case2PortValue0_3_5, case2PortValue0_3_6, case2PortValue0_3_7]
#print axioms case2PortValues0Part3

theorem case2PortKeys0Part3 : case2R0Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_3_0, case2PortKey0_3_1, case2PortKey0_3_2, case2PortKey0_3_3, case2PortKey0_3_4, case2PortKey0_3_5, case2PortKey0_3_6, case2PortKey0_3_7, True.intro⟩
#print axioms case2PortKeys0Part3

theorem case2PortValue0_4_0 : case2RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry32.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup32]
  decide +kernel
#print axioms case2PortValue0_4_0

theorem case2PortKey0_4_0 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem32)
#print axioms case2PortKey0_4_0

theorem case2PortValue0_4_1 : case2RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry33.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup33]
  decide +kernel
#print axioms case2PortValue0_4_1

theorem case2PortKey0_4_1 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem33)
#print axioms case2PortKey0_4_1

theorem case2PortValue0_4_2 : case2RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry34.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup34]
  decide +kernel
#print axioms case2PortValue0_4_2

theorem case2PortKey0_4_2 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem34)
#print axioms case2PortKey0_4_2

theorem case2PortValue0_4_3 : case2RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry35.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup35]
  decide +kernel
#print axioms case2PortValue0_4_3

theorem case2PortKey0_4_3 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey0_4_3

theorem case2PortValue0_4_4 : case2RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry36.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup36]
  decide +kernel
#print axioms case2PortValue0_4_4

theorem case2PortKey0_4_4 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey0_4_4

theorem case2PortValue0_4_5 : case2RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry37.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup37]
  decide +kernel
#print axioms case2PortValue0_4_5

theorem case2PortKey0_4_5 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem37)
#print axioms case2PortKey0_4_5

theorem case2PortValue0_4_6 : case2RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry38.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup38]
  decide +kernel
#print axioms case2PortValue0_4_6

theorem case2PortKey0_4_6 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem38)
#print axioms case2PortKey0_4_6

theorem case2PortValue0_4_7 : case2RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry39.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup39]
  decide +kernel
#print axioms case2PortValue0_4_7

theorem case2PortKey0_4_7 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem39)
#print axioms case2PortKey0_4_7

theorem case2PortValues0Part4 : case2R0Part4.all case2RowOk = true := by
  simp only [case2R0Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_4_0, case2PortValue0_4_1, case2PortValue0_4_2, case2PortValue0_4_3, case2PortValue0_4_4, case2PortValue0_4_5, case2PortValue0_4_6, case2PortValue0_4_7]
#print axioms case2PortValues0Part4

theorem case2PortKeys0Part4 : case2R0Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_4_0, case2PortKey0_4_1, case2PortKey0_4_2, case2PortKey0_4_3, case2PortKey0_4_4, case2PortKey0_4_5, case2PortKey0_4_6, case2PortKey0_4_7, True.intro⟩
#print axioms case2PortKeys0Part4

theorem case2PortValue0_5_0 : case2RowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry40.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup40]
  decide +kernel
#print axioms case2PortValue0_5_0

theorem case2PortKey0_5_0 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem40)
#print axioms case2PortKey0_5_0

theorem case2PortValue0_5_1 : case2RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry41.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup41]
  decide +kernel
#print axioms case2PortValue0_5_1

theorem case2PortKey0_5_1 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem41)
#print axioms case2PortKey0_5_1

theorem case2PortValue0_5_2 : case2RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry42.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup42]
  decide +kernel
#print axioms case2PortValue0_5_2

theorem case2PortKey0_5_2 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem42)
#print axioms case2PortKey0_5_2

theorem case2PortValue0_5_3 : case2RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry43.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup43]
  decide +kernel
#print axioms case2PortValue0_5_3

theorem case2PortKey0_5_3 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem43)
#print axioms case2PortKey0_5_3

theorem case2PortValue0_5_4 : case2RowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry44.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup44]
  decide +kernel
#print axioms case2PortValue0_5_4

theorem case2PortKey0_5_4 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem44)
#print axioms case2PortKey0_5_4

theorem case2PortValue0_5_5 : case2RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry45.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup45]
  decide +kernel
#print axioms case2PortValue0_5_5

theorem case2PortKey0_5_5 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem45)
#print axioms case2PortKey0_5_5

theorem case2PortValue0_5_6 : case2RowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry46.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup46]
  decide +kernel
#print axioms case2PortValue0_5_6

theorem case2PortKey0_5_6 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem46)
#print axioms case2PortKey0_5_6

theorem case2PortValue0_5_7 : case2RowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry47.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup47]
  decide +kernel
#print axioms case2PortValue0_5_7

theorem case2PortKey0_5_7 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem47)
#print axioms case2PortKey0_5_7

theorem case2PortValues0Part5 : case2R0Part5.all case2RowOk = true := by
  simp only [case2R0Part5, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_5_0, case2PortValue0_5_1, case2PortValue0_5_2, case2PortValue0_5_3, case2PortValue0_5_4, case2PortValue0_5_5, case2PortValue0_5_6, case2PortValue0_5_7]
#print axioms case2PortValues0Part5

theorem case2PortKeys0Part5 : case2R0Part5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_5_0, case2PortKey0_5_1, case2PortKey0_5_2, case2PortKey0_5_3, case2PortKey0_5_4, case2PortKey0_5_5, case2PortKey0_5_6, case2PortKey0_5_7, True.intro⟩
#print axioms case2PortKeys0Part5

theorem case2PortValue0_6_0 : case2RowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry48.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup48]
  decide +kernel
#print axioms case2PortValue0_6_0

theorem case2PortKey0_6_0 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem48)
#print axioms case2PortKey0_6_0

theorem case2PortValue0_6_1 : case2RowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry49.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup49]
  decide +kernel
#print axioms case2PortValue0_6_1

theorem case2PortKey0_6_1 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem49)
#print axioms case2PortKey0_6_1

theorem case2PortValue0_6_2 : case2RowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry50.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup50]
  decide +kernel
#print axioms case2PortValue0_6_2

theorem case2PortKey0_6_2 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem50)
#print axioms case2PortKey0_6_2

theorem case2PortValue0_6_3 : case2RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue0_6_3

theorem case2PortKey0_6_3 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey0_6_3

theorem case2PortValue0_6_4 : case2RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue0_6_4

theorem case2PortKey0_6_4 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey0_6_4

theorem case2PortValue0_6_5 : case2RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue0_6_5

theorem case2PortKey0_6_5 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey0_6_5

theorem case2PortValue0_6_6 : case2RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 0) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue0_6_6

theorem case2PortKey0_6_6 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey0_6_6

theorem case2PortValues0Part6 : case2R0Part6.all case2RowOk = true := by
  simp only [case2R0Part6, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_6_0, case2PortValue0_6_1, case2PortValue0_6_2, case2PortValue0_6_3, case2PortValue0_6_4, case2PortValue0_6_5, case2PortValue0_6_6]
#print axioms case2PortValues0Part6

theorem case2PortKeys0Part6 : case2R0Part6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_6_0, case2PortKey0_6_1, case2PortKey0_6_2, case2PortKey0_6_3, case2PortKey0_6_4, case2PortKey0_6_5, case2PortKey0_6_6, True.intro⟩
#print axioms case2PortKeys0Part6

theorem case2PortValues0 : case2R0.all case2RowOk = true := by
  simp only [case2R0, List.all_append, Bool.true_and, case2PortValues0Part0, case2PortValues0Part1, case2PortValues0Part2, case2PortValues0Part3, case2PortValues0Part4, case2PortValues0Part5, case2PortValues0Part6]
#print axioms case2PortValues0

theorem case2PortKeys0 : case2R0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0, List.all_append, Bool.true_and, case2PortKeys0Part0, case2PortKeys0Part1, case2PortKeys0Part2, case2PortKeys0Part3, case2PortKeys0Part4, case2PortKeys0Part5, case2PortKeys0Part6]
#print axioms case2PortKeys0

end Conjectures.Erdos.P931.FourThree
