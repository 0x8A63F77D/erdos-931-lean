module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue0_0_0 : case3RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue0_0_0

theorem case3PortKey0_0_0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey0_0_0

theorem case3PortValue0_0_1 : case3RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue0_0_1

theorem case3PortKey0_0_1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey0_0_1

theorem case3PortValue0_0_2 : case3RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue0_0_2

theorem case3PortKey0_0_2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey0_0_2

theorem case3PortValue0_0_3 : case3RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue0_0_3

theorem case3PortKey0_0_3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey0_0_3

theorem case3PortValue0_0_4 : case3RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue0_0_4

theorem case3PortKey0_0_4 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey0_0_4

theorem case3PortValue0_0_5 : case3RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue0_0_5

theorem case3PortKey0_0_5 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey0_0_5

theorem case3PortValue0_0_6 : case3RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry6.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup6]
  decide +kernel
#print axioms case3PortValue0_0_6

theorem case3PortKey0_0_6 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey0_0_6

theorem case3PortValue0_0_7 : case3RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry7.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup7]
  decide +kernel
#print axioms case3PortValue0_0_7

theorem case3PortKey0_0_7 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey0_0_7

theorem case3PortValues0Part0 : case3R0Part0.all case3RowOk = true := by
  simp only [case3R0Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_0_0, case3PortValue0_0_1, case3PortValue0_0_2, case3PortValue0_0_3, case3PortValue0_0_4, case3PortValue0_0_5, case3PortValue0_0_6, case3PortValue0_0_7]
#print axioms case3PortValues0Part0

theorem case3PortKeys0Part0 : case3R0Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_0_0, case3PortKey0_0_1, case3PortKey0_0_2, case3PortKey0_0_3, case3PortKey0_0_4, case3PortKey0_0_5, case3PortKey0_0_6, case3PortKey0_0_7, True.intro⟩
#print axioms case3PortKeys0Part0

theorem case3PortValue0_1_0 : case3RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry8.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup8]
  decide +kernel
#print axioms case3PortValue0_1_0

theorem case3PortKey0_1_0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem8)
#print axioms case3PortKey0_1_0

theorem case3PortValue0_1_1 : case3RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry9.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup9]
  decide +kernel
#print axioms case3PortValue0_1_1

theorem case3PortKey0_1_1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem9)
#print axioms case3PortKey0_1_1

theorem case3PortValue0_1_2 : case3RowOk ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry10.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup10]
  decide +kernel
#print axioms case3PortValue0_1_2

theorem case3PortKey0_1_2 : decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem10)
#print axioms case3PortKey0_1_2

theorem case3PortValue0_1_3 : case3RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue0_1_3

theorem case3PortKey0_1_3 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey0_1_3

theorem case3PortValue0_1_4 : case3RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue0_1_4

theorem case3PortKey0_1_4 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey0_1_4

theorem case3PortValue0_1_5 : case3RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue0_1_5

theorem case3PortKey0_1_5 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey0_1_5

theorem case3PortValue0_1_6 : case3RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue0_1_6

theorem case3PortKey0_1_6 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey0_1_6

theorem case3PortValue0_1_7 : case3RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry15.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup15]
  decide +kernel
#print axioms case3PortValue0_1_7

theorem case3PortKey0_1_7 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey0_1_7

theorem case3PortValues0Part1 : case3R0Part1.all case3RowOk = true := by
  simp only [case3R0Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_1_0, case3PortValue0_1_1, case3PortValue0_1_2, case3PortValue0_1_3, case3PortValue0_1_4, case3PortValue0_1_5, case3PortValue0_1_6, case3PortValue0_1_7]
#print axioms case3PortValues0Part1

theorem case3PortKeys0Part1 : case3R0Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_1_0, case3PortKey0_1_1, case3PortKey0_1_2, case3PortKey0_1_3, case3PortKey0_1_4, case3PortKey0_1_5, case3PortKey0_1_6, case3PortKey0_1_7, True.intro⟩
#print axioms case3PortKeys0Part1

theorem case3PortValue0_2_0 : case3RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry16.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup16]
  decide +kernel
#print axioms case3PortValue0_2_0

theorem case3PortKey0_2_0 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey0_2_0

theorem case3PortValue0_2_1 : case3RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry17.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup17]
  decide +kernel
#print axioms case3PortValue0_2_1

theorem case3PortKey0_2_1 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem17)
#print axioms case3PortKey0_2_1

theorem case3PortValue0_2_2 : case3RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry18.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup18]
  decide +kernel
#print axioms case3PortValue0_2_2

theorem case3PortKey0_2_2 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem18)
#print axioms case3PortKey0_2_2

theorem case3PortValue0_2_3 : case3RowOk ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry19.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup19]
  decide +kernel
#print axioms case3PortValue0_2_3

theorem case3PortKey0_2_3 : decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem19)
#print axioms case3PortKey0_2_3

theorem case3PortValue0_2_4 : case3RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue0_2_4

theorem case3PortKey0_2_4 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey0_2_4

theorem case3PortValue0_2_5 : case3RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue0_2_5

theorem case3PortKey0_2_5 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey0_2_5

theorem case3PortValue0_2_6 : case3RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry22.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup22]
  decide +kernel
#print axioms case3PortValue0_2_6

theorem case3PortKey0_2_6 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey0_2_6

theorem case3PortValue0_2_7 : case3RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry23.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup23]
  decide +kernel
#print axioms case3PortValue0_2_7

theorem case3PortKey0_2_7 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey0_2_7

theorem case3PortValues0Part2 : case3R0Part2.all case3RowOk = true := by
  simp only [case3R0Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_2_0, case3PortValue0_2_1, case3PortValue0_2_2, case3PortValue0_2_3, case3PortValue0_2_4, case3PortValue0_2_5, case3PortValue0_2_6, case3PortValue0_2_7]
#print axioms case3PortValues0Part2

theorem case3PortKeys0Part2 : case3R0Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_2_0, case3PortKey0_2_1, case3PortKey0_2_2, case3PortKey0_2_3, case3PortKey0_2_4, case3PortKey0_2_5, case3PortKey0_2_6, case3PortKey0_2_7, True.intro⟩
#print axioms case3PortKeys0Part2

theorem case3PortValue0_3_0 : case3RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry24.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup24]
  decide +kernel
#print axioms case3PortValue0_3_0

theorem case3PortKey0_3_0 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem24)
#print axioms case3PortKey0_3_0

theorem case3PortValue0_3_1 : case3RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry25.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup25]
  decide +kernel
#print axioms case3PortValue0_3_1

theorem case3PortKey0_3_1 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem25)
#print axioms case3PortKey0_3_1

theorem case3PortValue0_3_2 : case3RowOk ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry26.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup26]
  decide +kernel
#print axioms case3PortValue0_3_2

theorem case3PortKey0_3_2 : decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem26)
#print axioms case3PortKey0_3_2

theorem case3PortValue0_3_3 : case3RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry27.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup27]
  decide +kernel
#print axioms case3PortValue0_3_3

theorem case3PortKey0_3_3 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey0_3_3

theorem case3PortValue0_3_4 : case3RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry28.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup28]
  decide +kernel
#print axioms case3PortValue0_3_4

theorem case3PortKey0_3_4 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey0_3_4

theorem case3PortValue0_3_5 : case3RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry29.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup29]
  decide +kernel
#print axioms case3PortValue0_3_5

theorem case3PortKey0_3_5 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem29)
#print axioms case3PortKey0_3_5

theorem case3PortValue0_3_6 : case3RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry30.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup30]
  decide +kernel
#print axioms case3PortValue0_3_6

theorem case3PortKey0_3_6 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem30)
#print axioms case3PortKey0_3_6

theorem case3PortValue0_3_7 : case3RowOk ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry31.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup31]
  decide +kernel
#print axioms case3PortValue0_3_7

theorem case3PortKey0_3_7 : decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem31)
#print axioms case3PortKey0_3_7

theorem case3PortValues0Part3 : case3R0Part3.all case3RowOk = true := by
  simp only [case3R0Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_3_0, case3PortValue0_3_1, case3PortValue0_3_2, case3PortValue0_3_3, case3PortValue0_3_4, case3PortValue0_3_5, case3PortValue0_3_6, case3PortValue0_3_7]
#print axioms case3PortValues0Part3

theorem case3PortKeys0Part3 : case3R0Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_3_0, case3PortKey0_3_1, case3PortKey0_3_2, case3PortKey0_3_3, case3PortKey0_3_4, case3PortKey0_3_5, case3PortKey0_3_6, case3PortKey0_3_7, True.intro⟩
#print axioms case3PortKeys0Part3

theorem case3PortValue0_4_0 : case3RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry32.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup32]
  decide +kernel
#print axioms case3PortValue0_4_0

theorem case3PortKey0_4_0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem32)
#print axioms case3PortKey0_4_0

theorem case3PortValue0_4_1 : case3RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry33.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup33]
  decide +kernel
#print axioms case3PortValue0_4_1

theorem case3PortKey0_4_1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem33)
#print axioms case3PortKey0_4_1

theorem case3PortValue0_4_2 : case3RowOk ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry34.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup34]
  decide +kernel
#print axioms case3PortValue0_4_2

theorem case3PortKey0_4_2 : decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem34)
#print axioms case3PortKey0_4_2

theorem case3PortValue0_4_3 : case3RowOk ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry35.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup35]
  decide +kernel
#print axioms case3PortValue0_4_3

theorem case3PortKey0_4_3 : decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem35)
#print axioms case3PortKey0_4_3

theorem case3PortValue0_4_4 : case3RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry36.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup36]
  decide +kernel
#print axioms case3PortValue0_4_4

theorem case3PortKey0_4_4 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey0_4_4

theorem case3PortValue0_4_5 : case3RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry37.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup37]
  decide +kernel
#print axioms case3PortValue0_4_5

theorem case3PortKey0_4_5 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey0_4_5

theorem case3PortValue0_4_6 : case3RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry38.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup38]
  decide +kernel
#print axioms case3PortValue0_4_6

theorem case3PortKey0_4_6 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem38)
#print axioms case3PortKey0_4_6

theorem case3PortValue0_4_7 : case3RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry39.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup39]
  decide +kernel
#print axioms case3PortValue0_4_7

theorem case3PortKey0_4_7 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem39)
#print axioms case3PortKey0_4_7

theorem case3PortValues0Part4 : case3R0Part4.all case3RowOk = true := by
  simp only [case3R0Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_4_0, case3PortValue0_4_1, case3PortValue0_4_2, case3PortValue0_4_3, case3PortValue0_4_4, case3PortValue0_4_5, case3PortValue0_4_6, case3PortValue0_4_7]
#print axioms case3PortValues0Part4

theorem case3PortKeys0Part4 : case3R0Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_4_0, case3PortKey0_4_1, case3PortKey0_4_2, case3PortKey0_4_3, case3PortKey0_4_4, case3PortKey0_4_5, case3PortKey0_4_6, case3PortKey0_4_7, True.intro⟩
#print axioms case3PortKeys0Part4

theorem case3PortValue0_5_0 : case3RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry40.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup40]
  decide +kernel
#print axioms case3PortValue0_5_0

theorem case3PortKey0_5_0 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem40)
#print axioms case3PortKey0_5_0

theorem case3PortValue0_5_1 : case3RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry41.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup41]
  decide +kernel
#print axioms case3PortValue0_5_1

theorem case3PortKey0_5_1 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem41)
#print axioms case3PortKey0_5_1

theorem case3PortValue0_5_2 : case3RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry42.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup42]
  decide +kernel
#print axioms case3PortValue0_5_2

theorem case3PortKey0_5_2 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem42)
#print axioms case3PortKey0_5_2

theorem case3PortValue0_5_3 : case3RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry43.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup43]
  decide +kernel
#print axioms case3PortValue0_5_3

theorem case3PortKey0_5_3 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem43)
#print axioms case3PortKey0_5_3

theorem case3PortValue0_5_4 : case3RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry44.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup44]
  decide +kernel
#print axioms case3PortValue0_5_4

theorem case3PortKey0_5_4 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem44)
#print axioms case3PortKey0_5_4

theorem case3PortValue0_5_5 : case3RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry45.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup45]
  decide +kernel
#print axioms case3PortValue0_5_5

theorem case3PortKey0_5_5 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem45)
#print axioms case3PortKey0_5_5

theorem case3PortValue0_5_6 : case3RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry46.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup46]
  decide +kernel
#print axioms case3PortValue0_5_6

theorem case3PortKey0_5_6 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem46)
#print axioms case3PortKey0_5_6

theorem case3PortValue0_5_7 : case3RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry47.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup47]
  decide +kernel
#print axioms case3PortValue0_5_7

theorem case3PortKey0_5_7 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem47)
#print axioms case3PortKey0_5_7

theorem case3PortValues0Part5 : case3R0Part5.all case3RowOk = true := by
  simp only [case3R0Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_5_0, case3PortValue0_5_1, case3PortValue0_5_2, case3PortValue0_5_3, case3PortValue0_5_4, case3PortValue0_5_5, case3PortValue0_5_6, case3PortValue0_5_7]
#print axioms case3PortValues0Part5

theorem case3PortKeys0Part5 : case3R0Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_5_0, case3PortKey0_5_1, case3PortKey0_5_2, case3PortKey0_5_3, case3PortKey0_5_4, case3PortKey0_5_5, case3PortKey0_5_6, case3PortKey0_5_7, True.intro⟩
#print axioms case3PortKeys0Part5

theorem case3PortValue0_6_0 : case3RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry48.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup48]
  decide +kernel
#print axioms case3PortValue0_6_0

theorem case3PortKey0_6_0 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem48)
#print axioms case3PortKey0_6_0

theorem case3PortValue0_6_1 : case3RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue0_6_1

theorem case3PortKey0_6_1 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey0_6_1

theorem case3PortValue0_6_2 : case3RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry50.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup50]
  decide +kernel
#print axioms case3PortValue0_6_2

theorem case3PortKey0_6_2 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey0_6_2

theorem case3PortValue0_6_3 : case3RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry51.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup51]
  decide +kernel
#print axioms case3PortValue0_6_3

theorem case3PortKey0_6_3 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey0_6_3

theorem case3PortValue0_6_4 : case3RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry52.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup52]
  decide +kernel
#print axioms case3PortValue0_6_4

theorem case3PortKey0_6_4 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem52)
#print axioms case3PortKey0_6_4

theorem case3PortValue0_6_5 : case3RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry53.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup53]
  decide +kernel
#print axioms case3PortValue0_6_5

theorem case3PortKey0_6_5 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem53)
#print axioms case3PortKey0_6_5

theorem case3PortValue0_6_6 : case3RowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry54.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup54]
  decide +kernel
#print axioms case3PortValue0_6_6

theorem case3PortKey0_6_6 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem54)
#print axioms case3PortKey0_6_6

theorem case3PortValue0_6_7 : case3RowOk ((0,⟨1,0,2,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry55.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup55]
  decide +kernel
#print axioms case3PortValue0_6_7

theorem case3PortKey0_6_7 : decide (((0,⟨1,0,2,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem55)
#print axioms case3PortKey0_6_7

theorem case3PortValues0Part6 : case3R0Part6.all case3RowOk = true := by
  simp only [case3R0Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_6_0, case3PortValue0_6_1, case3PortValue0_6_2, case3PortValue0_6_3, case3PortValue0_6_4, case3PortValue0_6_5, case3PortValue0_6_6, case3PortValue0_6_7]
#print axioms case3PortValues0Part6

theorem case3PortKeys0Part6 : case3R0Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_6_0, case3PortKey0_6_1, case3PortKey0_6_2, case3PortKey0_6_3, case3PortKey0_6_4, case3PortKey0_6_5, case3PortKey0_6_6, case3PortKey0_6_7, True.intro⟩
#print axioms case3PortKeys0Part6

theorem case3PortValue0_7_0 : case3RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry56.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup56]
  decide +kernel
#print axioms case3PortValue0_7_0

theorem case3PortKey0_7_0 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey0_7_0

theorem case3PortValue0_7_1 : case3RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry57.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup57]
  decide +kernel
#print axioms case3PortValue0_7_1

theorem case3PortKey0_7_1 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem57)
#print axioms case3PortKey0_7_1

theorem case3PortValue0_7_2 : case3RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry58.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup58]
  decide +kernel
#print axioms case3PortValue0_7_2

theorem case3PortKey0_7_2 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem58)
#print axioms case3PortKey0_7_2

theorem case3PortValue0_7_3 : case3RowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry59.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup59]
  decide +kernel
#print axioms case3PortValue0_7_3

theorem case3PortKey0_7_3 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem59)
#print axioms case3PortKey0_7_3

theorem case3PortValue0_7_4 : case3RowOk ((0,⟨1,0,2,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry60.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup60]
  decide +kernel
#print axioms case3PortValue0_7_4

theorem case3PortKey0_7_4 : decide (((0,⟨1,0,2,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem60)
#print axioms case3PortKey0_7_4

theorem case3PortValue0_7_5 : case3RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry61.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup61]
  decide +kernel
#print axioms case3PortValue0_7_5

theorem case3PortKey0_7_5 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem61)
#print axioms case3PortKey0_7_5

theorem case3PortValue0_7_6 : case3RowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry62.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup62]
  decide +kernel
#print axioms case3PortValue0_7_6

theorem case3PortKey0_7_6 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem62)
#print axioms case3PortKey0_7_6

theorem case3PortValue0_7_7 : case3RowOk ((0,⟨1,0,2,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry63.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup63]
  decide +kernel
#print axioms case3PortValue0_7_7

theorem case3PortKey0_7_7 : decide (((0,⟨1,0,2,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem63)
#print axioms case3PortKey0_7_7

theorem case3PortValues0Part7 : case3R0Part7.all case3RowOk = true := by
  simp only [case3R0Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_7_0, case3PortValue0_7_1, case3PortValue0_7_2, case3PortValue0_7_3, case3PortValue0_7_4, case3PortValue0_7_5, case3PortValue0_7_6, case3PortValue0_7_7]
#print axioms case3PortValues0Part7

theorem case3PortKeys0Part7 : case3R0Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_7_0, case3PortKey0_7_1, case3PortKey0_7_2, case3PortKey0_7_3, case3PortKey0_7_4, case3PortKey0_7_5, case3PortKey0_7_6, case3PortKey0_7_7, True.intro⟩
#print axioms case3PortKeys0Part7

theorem case3PortValue0_8_0 : case3RowOk ((0,⟨1,0,2,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry64.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup64]
  decide +kernel
#print axioms case3PortValue0_8_0

theorem case3PortKey0_8_0 : decide (((0,⟨1,0,2,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem64)
#print axioms case3PortKey0_8_0

theorem case3PortValue0_8_1 : case3RowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry65.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup65]
  decide +kernel
#print axioms case3PortValue0_8_1

theorem case3PortKey0_8_1 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem65)
#print axioms case3PortKey0_8_1

theorem case3PortValue0_8_2 : case3RowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry66.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup66]
  decide +kernel
#print axioms case3PortValue0_8_2

theorem case3PortKey0_8_2 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem66)
#print axioms case3PortKey0_8_2

theorem case3PortValue0_8_3 : case3RowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry67.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup67]
  decide +kernel
#print axioms case3PortValue0_8_3

theorem case3PortKey0_8_3 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem67)
#print axioms case3PortKey0_8_3

theorem case3PortValue0_8_4 : case3RowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry68.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup68]
  decide +kernel
#print axioms case3PortValue0_8_4

theorem case3PortKey0_8_4 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem68)
#print axioms case3PortKey0_8_4

theorem case3PortValue0_8_5 : case3RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue0_8_5

theorem case3PortKey0_8_5 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey0_8_5

theorem case3PortValue0_8_6 : case3RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue0_8_6

theorem case3PortKey0_8_6 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey0_8_6

theorem case3PortValue0_8_7 : case3RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue0_8_7

theorem case3PortKey0_8_7 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey0_8_7

theorem case3PortValues0Part8 : case3R0Part8.all case3RowOk = true := by
  simp only [case3R0Part8, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_8_0, case3PortValue0_8_1, case3PortValue0_8_2, case3PortValue0_8_3, case3PortValue0_8_4, case3PortValue0_8_5, case3PortValue0_8_6, case3PortValue0_8_7]
#print axioms case3PortValues0Part8

theorem case3PortKeys0Part8 : case3R0Part8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_8_0, case3PortKey0_8_1, case3PortKey0_8_2, case3PortKey0_8_3, case3PortKey0_8_4, case3PortKey0_8_5, case3PortKey0_8_6, case3PortKey0_8_7, True.intro⟩
#print axioms case3PortKeys0Part8

theorem case3PortValue0_9_0 : case3RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue0_9_0

theorem case3PortKey0_9_0 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey0_9_0

theorem case3PortValue0_9_1 : case3RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue0_9_1

theorem case3PortKey0_9_1 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey0_9_1

theorem case3PortValue0_9_2 : case3RowOk ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue0_9_2

theorem case3PortKey0_9_2 : decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey0_9_2

theorem case3PortValue0_9_3 : case3RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue0_9_3

theorem case3PortKey0_9_3 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey0_9_3

theorem case3PortValue0_9_4 : case3RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue0_9_4

theorem case3PortKey0_9_4 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey0_9_4

theorem case3PortValue0_9_5 : case3RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue0_9_5

theorem case3PortKey0_9_5 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey0_9_5

theorem case3PortValue0_9_6 : case3RowOk ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue0_9_6

theorem case3PortKey0_9_6 : decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey0_9_6

theorem case3PortValue0_9_7 : case3RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue0_9_7

theorem case3PortKey0_9_7 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey0_9_7

theorem case3PortValues0Part9 : case3R0Part9.all case3RowOk = true := by
  simp only [case3R0Part9, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_9_0, case3PortValue0_9_1, case3PortValue0_9_2, case3PortValue0_9_3, case3PortValue0_9_4, case3PortValue0_9_5, case3PortValue0_9_6, case3PortValue0_9_7]
#print axioms case3PortValues0Part9

theorem case3PortKeys0Part9 : case3R0Part9.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part9, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_9_0, case3PortKey0_9_1, case3PortKey0_9_2, case3PortKey0_9_3, case3PortKey0_9_4, case3PortKey0_9_5, case3PortKey0_9_6, case3PortKey0_9_7, True.intro⟩
#print axioms case3PortKeys0Part9

theorem case3PortValue0_10_0 : case3RowOk ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue0_10_0

theorem case3PortKey0_10_0 : decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey0_10_0

theorem case3PortValue0_10_1 : case3RowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue0_10_1

theorem case3PortKey0_10_1 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey0_10_1

theorem case3PortValue0_10_2 : case3RowOk ((0,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 0) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue0_10_2

theorem case3PortKey0_10_2 : decide (((0,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey0_10_2

theorem case3PortValues0Part10 : case3R0Part10.all case3RowOk = true := by
  simp only [case3R0Part10, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_10_0, case3PortValue0_10_1, case3PortValue0_10_2]
#print axioms case3PortValues0Part10

theorem case3PortKeys0Part10 : case3R0Part10.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part10, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_10_0, case3PortKey0_10_1, case3PortKey0_10_2, True.intro⟩
#print axioms case3PortKeys0Part10

theorem case3PortValues0 : case3R0.all case3RowOk = true := by
  simp only [case3R0, List.all_append, Bool.true_and, case3PortValues0Part0, case3PortValues0Part1, case3PortValues0Part2, case3PortValues0Part3, case3PortValues0Part4, case3PortValues0Part5, case3PortValues0Part6, case3PortValues0Part7, case3PortValues0Part8, case3PortValues0Part9, case3PortValues0Part10]
#print axioms case3PortValues0

theorem case3PortKeys0 : case3R0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0, List.all_append, Bool.true_and, case3PortKeys0Part0, case3PortKeys0Part1, case3PortKeys0Part2, case3PortKeys0Part3, case3PortKeys0Part4, case3PortKeys0Part5, case3PortKeys0Part6, case3PortKeys0Part7, case3PortKeys0Part8, case3PortKeys0Part9, case3PortKeys0Part10]
#print axioms case3PortKeys0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue1_0_0 : case3RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue1_0_0

theorem case3PortKey1_0_0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey1_0_0

theorem case3PortValue1_0_1 : case3RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue1_0_1

theorem case3PortKey1_0_1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey1_0_1

theorem case3PortValue1_0_2 : case3RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue1_0_2

theorem case3PortKey1_0_2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey1_0_2

theorem case3PortValue1_0_3 : case3RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue1_0_3

theorem case3PortKey1_0_3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey1_0_3

theorem case3PortValue1_0_4 : case3RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue1_0_4

theorem case3PortKey1_0_4 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey1_0_4

theorem case3PortValue1_0_5 : case3RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue1_0_5

theorem case3PortKey1_0_5 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey1_0_5

theorem case3PortValue1_0_6 : case3RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry6.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup6]
  decide +kernel
#print axioms case3PortValue1_0_6

theorem case3PortKey1_0_6 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey1_0_6

theorem case3PortValue1_0_7 : case3RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry7.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup7]
  decide +kernel
#print axioms case3PortValue1_0_7

theorem case3PortKey1_0_7 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey1_0_7

theorem case3PortValues1Part0 : case3R1Part0.all case3RowOk = true := by
  simp only [case3R1Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_0_0, case3PortValue1_0_1, case3PortValue1_0_2, case3PortValue1_0_3, case3PortValue1_0_4, case3PortValue1_0_5, case3PortValue1_0_6, case3PortValue1_0_7]
#print axioms case3PortValues1Part0

theorem case3PortKeys1Part0 : case3R1Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_0_0, case3PortKey1_0_1, case3PortKey1_0_2, case3PortKey1_0_3, case3PortKey1_0_4, case3PortKey1_0_5, case3PortKey1_0_6, case3PortKey1_0_7, True.intro⟩
#print axioms case3PortKeys1Part0

theorem case3PortValue1_1_0 : case3RowOk ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry8.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup8]
  decide +kernel
#print axioms case3PortValue1_1_0

theorem case3PortKey1_1_0 : decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem8)
#print axioms case3PortKey1_1_0

theorem case3PortValue1_1_1 : case3RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue1_1_1

theorem case3PortKey1_1_1 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey1_1_1

theorem case3PortValue1_1_2 : case3RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue1_1_2

theorem case3PortKey1_1_2 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey1_1_2

theorem case3PortValue1_1_3 : case3RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue1_1_3

theorem case3PortKey1_1_3 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey1_1_3

theorem case3PortValue1_1_4 : case3RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue1_1_4

theorem case3PortKey1_1_4 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey1_1_4

theorem case3PortValue1_1_5 : case3RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry15.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup15]
  decide +kernel
#print axioms case3PortValue1_1_5

theorem case3PortKey1_1_5 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey1_1_5

theorem case3PortValue1_1_6 : case3RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry16.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup16]
  decide +kernel
#print axioms case3PortValue1_1_6

theorem case3PortKey1_1_6 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey1_1_6

theorem case3PortValue1_1_7 : case3RowOk ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry17.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup17]
  decide +kernel
#print axioms case3PortValue1_1_7

theorem case3PortKey1_1_7 : decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem17)
#print axioms case3PortKey1_1_7

theorem case3PortValues1Part1 : case3R1Part1.all case3RowOk = true := by
  simp only [case3R1Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_1_0, case3PortValue1_1_1, case3PortValue1_1_2, case3PortValue1_1_3, case3PortValue1_1_4, case3PortValue1_1_5, case3PortValue1_1_6, case3PortValue1_1_7]
#print axioms case3PortValues1Part1

theorem case3PortKeys1Part1 : case3R1Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_1_0, case3PortKey1_1_1, case3PortKey1_1_2, case3PortKey1_1_3, case3PortKey1_1_4, case3PortKey1_1_5, case3PortKey1_1_6, case3PortKey1_1_7, True.intro⟩
#print axioms case3PortKeys1Part1

theorem case3PortValue1_2_0 : case3RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue1_2_0

theorem case3PortKey1_2_0 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey1_2_0

theorem case3PortValue1_2_1 : case3RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue1_2_1

theorem case3PortKey1_2_1 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey1_2_1

theorem case3PortValue1_2_2 : case3RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry22.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup22]
  decide +kernel
#print axioms case3PortValue1_2_2

theorem case3PortKey1_2_2 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey1_2_2

theorem case3PortValue1_2_3 : case3RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry23.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup23]
  decide +kernel
#print axioms case3PortValue1_2_3

theorem case3PortKey1_2_3 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey1_2_3

theorem case3PortValue1_2_4 : case3RowOk ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry24.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup24]
  decide +kernel
#print axioms case3PortValue1_2_4

theorem case3PortKey1_2_4 : decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem24)
#print axioms case3PortKey1_2_4

theorem case3PortValue1_2_5 : case3RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry27.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup27]
  decide +kernel
#print axioms case3PortValue1_2_5

theorem case3PortKey1_2_5 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey1_2_5

theorem case3PortValue1_2_6 : case3RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry28.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup28]
  decide +kernel
#print axioms case3PortValue1_2_6

theorem case3PortKey1_2_6 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey1_2_6

theorem case3PortValue1_2_7 : case3RowOk ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry29.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup29]
  decide +kernel
#print axioms case3PortValue1_2_7

theorem case3PortKey1_2_7 : decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem29)
#print axioms case3PortKey1_2_7

theorem case3PortValues1Part2 : case3R1Part2.all case3RowOk = true := by
  simp only [case3R1Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_2_0, case3PortValue1_2_1, case3PortValue1_2_2, case3PortValue1_2_3, case3PortValue1_2_4, case3PortValue1_2_5, case3PortValue1_2_6, case3PortValue1_2_7]
#print axioms case3PortValues1Part2

theorem case3PortKeys1Part2 : case3R1Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_2_0, case3PortKey1_2_1, case3PortKey1_2_2, case3PortKey1_2_3, case3PortKey1_2_4, case3PortKey1_2_5, case3PortKey1_2_6, case3PortKey1_2_7, True.intro⟩
#print axioms case3PortKeys1Part2

theorem case3PortValue1_3_0 : case3RowOk ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry32.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup32]
  decide +kernel
#print axioms case3PortValue1_3_0

theorem case3PortKey1_3_0 : decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem32)
#print axioms case3PortKey1_3_0

theorem case3PortValue1_3_1 : case3RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry36.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup36]
  decide +kernel
#print axioms case3PortValue1_3_1

theorem case3PortKey1_3_1 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey1_3_1

theorem case3PortValue1_3_2 : case3RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry37.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup37]
  decide +kernel
#print axioms case3PortValue1_3_2

theorem case3PortKey1_3_2 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey1_3_2

theorem case3PortValue1_3_3 : case3RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue1_3_3

theorem case3PortKey1_3_3 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey1_3_3

theorem case3PortValue1_3_4 : case3RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry50.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup50]
  decide +kernel
#print axioms case3PortValue1_3_4

theorem case3PortKey1_3_4 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey1_3_4

theorem case3PortValue1_3_5 : case3RowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry51.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup51]
  decide +kernel
#print axioms case3PortValue1_3_5

theorem case3PortKey1_3_5 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey1_3_5

theorem case3PortValue1_3_6 : case3RowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry52.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup52]
  decide +kernel
#print axioms case3PortValue1_3_6

theorem case3PortKey1_3_6 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem52)
#print axioms case3PortKey1_3_6

theorem case3PortValue1_3_7 : case3RowOk ((1,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry53.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup53]
  decide +kernel
#print axioms case3PortValue1_3_7

theorem case3PortKey1_3_7 : decide (((1,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem53)
#print axioms case3PortKey1_3_7

theorem case3PortValues1Part3 : case3R1Part3.all case3RowOk = true := by
  simp only [case3R1Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_3_0, case3PortValue1_3_1, case3PortValue1_3_2, case3PortValue1_3_3, case3PortValue1_3_4, case3PortValue1_3_5, case3PortValue1_3_6, case3PortValue1_3_7]
#print axioms case3PortValues1Part3

theorem case3PortKeys1Part3 : case3R1Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_3_0, case3PortKey1_3_1, case3PortKey1_3_2, case3PortKey1_3_3, case3PortKey1_3_4, case3PortKey1_3_5, case3PortKey1_3_6, case3PortKey1_3_7, True.intro⟩
#print axioms case3PortKeys1Part3

theorem case3PortValue1_4_0 : case3RowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry56.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup56]
  decide +kernel
#print axioms case3PortValue1_4_0

theorem case3PortKey1_4_0 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey1_4_0

theorem case3PortValue1_4_1 : case3RowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry57.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup57]
  decide +kernel
#print axioms case3PortValue1_4_1

theorem case3PortKey1_4_1 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem57)
#print axioms case3PortKey1_4_1

theorem case3PortValue1_4_2 : case3RowOk ((1,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry58.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup58]
  decide +kernel
#print axioms case3PortValue1_4_2

theorem case3PortKey1_4_2 : decide (((1,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem58)
#print axioms case3PortKey1_4_2

theorem case3PortValue1_4_3 : case3RowOk ((1,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry61.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup61]
  decide +kernel
#print axioms case3PortValue1_4_3

theorem case3PortKey1_4_3 : decide (((1,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem61)
#print axioms case3PortKey1_4_3

theorem case3PortValue1_4_4 : case3RowOk ((1,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry65.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup65]
  decide +kernel
#print axioms case3PortValue1_4_4

theorem case3PortKey1_4_4 : decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem65)
#print axioms case3PortKey1_4_4

theorem case3PortValue1_4_5 : case3RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue1_4_5

theorem case3PortKey1_4_5 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey1_4_5

theorem case3PortValue1_4_6 : case3RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue1_4_6

theorem case3PortKey1_4_6 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey1_4_6

theorem case3PortValue1_4_7 : case3RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue1_4_7

theorem case3PortKey1_4_7 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey1_4_7

theorem case3PortValues1Part4 : case3R1Part4.all case3RowOk = true := by
  simp only [case3R1Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_4_0, case3PortValue1_4_1, case3PortValue1_4_2, case3PortValue1_4_3, case3PortValue1_4_4, case3PortValue1_4_5, case3PortValue1_4_6, case3PortValue1_4_7]
#print axioms case3PortValues1Part4

theorem case3PortKeys1Part4 : case3R1Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_4_0, case3PortKey1_4_1, case3PortKey1_4_2, case3PortKey1_4_3, case3PortKey1_4_4, case3PortKey1_4_5, case3PortKey1_4_6, case3PortKey1_4_7, True.intro⟩
#print axioms case3PortKeys1Part4

theorem case3PortValue1_5_0 : case3RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue1_5_0

theorem case3PortKey1_5_0 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey1_5_0

theorem case3PortValue1_5_1 : case3RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue1_5_1

theorem case3PortKey1_5_1 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey1_5_1

theorem case3PortValue1_5_2 : case3RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue1_5_2

theorem case3PortKey1_5_2 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey1_5_2

theorem case3PortValue1_5_3 : case3RowOk ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue1_5_3

theorem case3PortKey1_5_3 : decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey1_5_3

theorem case3PortValue1_5_4 : case3RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue1_5_4

theorem case3PortKey1_5_4 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey1_5_4

theorem case3PortValue1_5_5 : case3RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue1_5_5

theorem case3PortKey1_5_5 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey1_5_5

theorem case3PortValue1_5_6 : case3RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue1_5_6

theorem case3PortKey1_5_6 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey1_5_6

theorem case3PortValue1_5_7 : case3RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue1_5_7

theorem case3PortKey1_5_7 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey1_5_7

theorem case3PortValues1Part5 : case3R1Part5.all case3RowOk = true := by
  simp only [case3R1Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_5_0, case3PortValue1_5_1, case3PortValue1_5_2, case3PortValue1_5_3, case3PortValue1_5_4, case3PortValue1_5_5, case3PortValue1_5_6, case3PortValue1_5_7]
#print axioms case3PortValues1Part5

theorem case3PortKeys1Part5 : case3R1Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_5_0, case3PortKey1_5_1, case3PortKey1_5_2, case3PortKey1_5_3, case3PortKey1_5_4, case3PortKey1_5_5, case3PortKey1_5_6, case3PortKey1_5_7, True.intro⟩
#print axioms case3PortKeys1Part5

theorem case3PortValue1_6_0 : case3RowOk ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue1_6_0

theorem case3PortKey1_6_0 : decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey1_6_0

theorem case3PortValue1_6_1 : case3RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue1_6_1

theorem case3PortKey1_6_1 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey1_6_1

theorem case3PortValue1_6_2 : case3RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue1_6_2

theorem case3PortKey1_6_2 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey1_6_2

theorem case3PortValue1_6_3 : case3RowOk ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue1_6_3

theorem case3PortKey1_6_3 : decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey1_6_3

theorem case3PortValue1_6_4 : case3RowOk ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue1_6_4

theorem case3PortKey1_6_4 : decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey1_6_4

theorem case3PortValue1_6_5 : case3RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue1_6_5

theorem case3PortKey1_6_5 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey1_6_5

theorem case3PortValue1_6_6 : case3RowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue1_6_6

theorem case3PortKey1_6_6 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey1_6_6

theorem case3PortValue1_6_7 : case3RowOk ((1,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue1_6_7

theorem case3PortKey1_6_7 : decide (((1,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey1_6_7

theorem case3PortValues1Part6 : case3R1Part6.all case3RowOk = true := by
  simp only [case3R1Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_6_0, case3PortValue1_6_1, case3PortValue1_6_2, case3PortValue1_6_3, case3PortValue1_6_4, case3PortValue1_6_5, case3PortValue1_6_6, case3PortValue1_6_7]
#print axioms case3PortValues1Part6

theorem case3PortKeys1Part6 : case3R1Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_6_0, case3PortKey1_6_1, case3PortKey1_6_2, case3PortKey1_6_3, case3PortKey1_6_4, case3PortKey1_6_5, case3PortKey1_6_6, case3PortKey1_6_7, True.intro⟩
#print axioms case3PortKeys1Part6

theorem case3PortValue1_7_0 : case3RowOk ((1,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 1) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue1_7_0

theorem case3PortKey1_7_0 : decide (((1,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey1_7_0

theorem case3PortValues1Part7 : case3R1Part7.all case3RowOk = true := by
  simp only [case3R1Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_7_0]
#print axioms case3PortValues1Part7

theorem case3PortKeys1Part7 : case3R1Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_7_0, True.intro⟩
#print axioms case3PortKeys1Part7

theorem case3PortValues1 : case3R1.all case3RowOk = true := by
  simp only [case3R1, List.all_append, Bool.true_and, case3PortValues1Part0, case3PortValues1Part1, case3PortValues1Part2, case3PortValues1Part3, case3PortValues1Part4, case3PortValues1Part5, case3PortValues1Part6, case3PortValues1Part7]
#print axioms case3PortValues1

theorem case3PortKeys1 : case3R1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1, List.all_append, Bool.true_and, case3PortKeys1Part0, case3PortKeys1Part1, case3PortKeys1Part2, case3PortKeys1Part3, case3PortKeys1Part4, case3PortKeys1Part5, case3PortKeys1Part6, case3PortKeys1Part7]
#print axioms case3PortKeys1

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue2_0_0 : case3RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue2_0_0

theorem case3PortKey2_0_0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey2_0_0

theorem case3PortValue2_0_1 : case3RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue2_0_1

theorem case3PortKey2_0_1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey2_0_1

theorem case3PortValue2_0_2 : case3RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue2_0_2

theorem case3PortKey2_0_2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey2_0_2

theorem case3PortValue2_0_3 : case3RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue2_0_3

theorem case3PortKey2_0_3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey2_0_3

theorem case3PortValue2_0_4 : case3RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue2_0_4

theorem case3PortKey2_0_4 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey2_0_4

theorem case3PortValue2_0_5 : case3RowOk ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue2_0_5

theorem case3PortKey2_0_5 : decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey2_0_5

theorem case3PortValue2_0_6 : case3RowOk ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry6.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup6]
  decide +kernel
#print axioms case3PortValue2_0_6

theorem case3PortKey2_0_6 : decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey2_0_6

theorem case3PortValue2_0_7 : case3RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue2_0_7

theorem case3PortKey2_0_7 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey2_0_7

theorem case3PortValues2Part0 : case3R2Part0.all case3RowOk = true := by
  simp only [case3R2Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_0_0, case3PortValue2_0_1, case3PortValue2_0_2, case3PortValue2_0_3, case3PortValue2_0_4, case3PortValue2_0_5, case3PortValue2_0_6, case3PortValue2_0_7]
#print axioms case3PortValues2Part0

theorem case3PortKeys2Part0 : case3R2Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_0_0, case3PortKey2_0_1, case3PortKey2_0_2, case3PortKey2_0_3, case3PortKey2_0_4, case3PortKey2_0_5, case3PortKey2_0_6, case3PortKey2_0_7, True.intro⟩
#print axioms case3PortKeys2Part0

theorem case3PortValue2_1_0 : case3RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue2_1_0

theorem case3PortKey2_1_0 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey2_1_0

theorem case3PortValue2_1_1 : case3RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue2_1_1

theorem case3PortKey2_1_1 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey2_1_1

theorem case3PortValue2_1_2 : case3RowOk ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue2_1_2

theorem case3PortKey2_1_2 : decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey2_1_2

theorem case3PortValue2_1_3 : case3RowOk ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry15.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup15]
  decide +kernel
#print axioms case3PortValue2_1_3

theorem case3PortKey2_1_3 : decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey2_1_3

theorem case3PortValue2_1_4 : case3RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue2_1_4

theorem case3PortKey2_1_4 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey2_1_4

theorem case3PortValue2_1_5 : case3RowOk ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue2_1_5

theorem case3PortKey2_1_5 : decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey2_1_5

theorem case3PortValue2_1_6 : case3RowOk ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry22.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup22]
  decide +kernel
#print axioms case3PortValue2_1_6

theorem case3PortKey2_1_6 : decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey2_1_6

theorem case3PortValue2_1_7 : case3RowOk ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry27.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup27]
  decide +kernel
#print axioms case3PortValue2_1_7

theorem case3PortKey2_1_7 : decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey2_1_7

theorem case3PortValues2Part1 : case3R2Part1.all case3RowOk = true := by
  simp only [case3R2Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_1_0, case3PortValue2_1_1, case3PortValue2_1_2, case3PortValue2_1_3, case3PortValue2_1_4, case3PortValue2_1_5, case3PortValue2_1_6, case3PortValue2_1_7]
#print axioms case3PortValues2Part1

theorem case3PortKeys2Part1 : case3R2Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_1_0, case3PortKey2_1_1, case3PortKey2_1_2, case3PortKey2_1_3, case3PortKey2_1_4, case3PortKey2_1_5, case3PortKey2_1_6, case3PortKey2_1_7, True.intro⟩
#print axioms case3PortKeys2Part1

theorem case3PortValue2_2_0 : case3RowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue2_2_0

theorem case3PortKey2_2_0 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey2_2_0

theorem case3PortValue2_2_1 : case3RowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry50.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup50]
  decide +kernel
#print axioms case3PortValue2_2_1

theorem case3PortKey2_2_1 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey2_2_1

theorem case3PortValue2_2_2 : case3RowOk ((2,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry51.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup51]
  decide +kernel
#print axioms case3PortValue2_2_2

theorem case3PortKey2_2_2 : decide (((2,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey2_2_2

theorem case3PortValue2_2_3 : case3RowOk ((2,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry56.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup56]
  decide +kernel
#print axioms case3PortValue2_2_3

theorem case3PortKey2_2_3 : decide (((2,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey2_2_3

theorem case3PortValue2_2_4 : case3RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue2_2_4

theorem case3PortKey2_2_4 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey2_2_4

theorem case3PortValue2_2_5 : case3RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue2_2_5

theorem case3PortKey2_2_5 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey2_2_5

theorem case3PortValue2_2_6 : case3RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue2_2_6

theorem case3PortKey2_2_6 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey2_2_6

theorem case3PortValue2_2_7 : case3RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue2_2_7

theorem case3PortKey2_2_7 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey2_2_7

theorem case3PortValues2Part2 : case3R2Part2.all case3RowOk = true := by
  simp only [case3R2Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_2_0, case3PortValue2_2_1, case3PortValue2_2_2, case3PortValue2_2_3, case3PortValue2_2_4, case3PortValue2_2_5, case3PortValue2_2_6, case3PortValue2_2_7]
#print axioms case3PortValues2Part2

theorem case3PortKeys2Part2 : case3R2Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_2_0, case3PortKey2_2_1, case3PortKey2_2_2, case3PortKey2_2_3, case3PortKey2_2_4, case3PortKey2_2_5, case3PortKey2_2_6, case3PortKey2_2_7, True.intro⟩
#print axioms case3PortKeys2Part2

theorem case3PortValue2_3_0 : case3RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue2_3_0

theorem case3PortKey2_3_0 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey2_3_0

theorem case3PortValue2_3_1 : case3RowOk ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue2_3_1

theorem case3PortKey2_3_1 : decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey2_3_1

theorem case3PortValue2_3_2 : case3RowOk ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue2_3_2

theorem case3PortKey2_3_2 : decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey2_3_2

theorem case3PortValue2_3_3 : case3RowOk ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue2_3_3

theorem case3PortKey2_3_3 : decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey2_3_3

theorem case3PortValue2_3_4 : case3RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue2_3_4

theorem case3PortKey2_3_4 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey2_3_4

theorem case3PortValue2_3_5 : case3RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue2_3_5

theorem case3PortKey2_3_5 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey2_3_5

theorem case3PortValue2_3_6 : case3RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue2_3_6

theorem case3PortKey2_3_6 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey2_3_6

theorem case3PortValue2_3_7 : case3RowOk ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue2_3_7

theorem case3PortKey2_3_7 : decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey2_3_7

theorem case3PortValues2Part3 : case3R2Part3.all case3RowOk = true := by
  simp only [case3R2Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_3_0, case3PortValue2_3_1, case3PortValue2_3_2, case3PortValue2_3_3, case3PortValue2_3_4, case3PortValue2_3_5, case3PortValue2_3_6, case3PortValue2_3_7]
#print axioms case3PortValues2Part3

theorem case3PortKeys2Part3 : case3R2Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_3_0, case3PortKey2_3_1, case3PortKey2_3_2, case3PortKey2_3_3, case3PortKey2_3_4, case3PortKey2_3_5, case3PortKey2_3_6, case3PortKey2_3_7, True.intro⟩
#print axioms case3PortKeys2Part3

theorem case3PortValue2_4_0 : case3RowOk ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue2_4_0

theorem case3PortKey2_4_0 : decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey2_4_0

theorem case3PortValue2_4_1 : case3RowOk ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue2_4_1

theorem case3PortKey2_4_1 : decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey2_4_1

theorem case3PortValue2_4_2 : case3RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue2_4_2

theorem case3PortKey2_4_2 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey2_4_2

theorem case3PortValue2_4_3 : case3RowOk ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue2_4_3

theorem case3PortKey2_4_3 : decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey2_4_3

theorem case3PortValue2_4_4 : case3RowOk ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue2_4_4

theorem case3PortKey2_4_4 : decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey2_4_4

theorem case3PortValue2_4_5 : case3RowOk ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue2_4_5

theorem case3PortKey2_4_5 : decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey2_4_5

theorem case3PortValue2_4_6 : case3RowOk ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue2_4_6

theorem case3PortKey2_4_6 : decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey2_4_6

theorem case3PortValue2_4_7 : case3RowOk ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue2_4_7

theorem case3PortKey2_4_7 : decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey2_4_7

theorem case3PortValues2Part4 : case3R2Part4.all case3RowOk = true := by
  simp only [case3R2Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_4_0, case3PortValue2_4_1, case3PortValue2_4_2, case3PortValue2_4_3, case3PortValue2_4_4, case3PortValue2_4_5, case3PortValue2_4_6, case3PortValue2_4_7]
#print axioms case3PortValues2Part4

theorem case3PortKeys2Part4 : case3R2Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_4_0, case3PortKey2_4_1, case3PortKey2_4_2, case3PortKey2_4_3, case3PortKey2_4_4, case3PortKey2_4_5, case3PortKey2_4_6, case3PortKey2_4_7, True.intro⟩
#print axioms case3PortKeys2Part4

theorem case3PortValue2_5_0 : case3RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue2_5_0

theorem case3PortKey2_5_0 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey2_5_0

theorem case3PortValue2_5_1 : case3RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue2_5_1

theorem case3PortKey2_5_1 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey2_5_1

theorem case3PortValue2_5_2 : case3RowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue2_5_2

theorem case3PortKey2_5_2 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey2_5_2

theorem case3PortValue2_5_3 : case3RowOk ((2,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue2_5_3

theorem case3PortKey2_5_3 : decide (((2,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey2_5_3

theorem case3PortValue2_5_4 : case3RowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue2_5_4

theorem case3PortKey2_5_4 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey2_5_4

theorem case3PortValue2_5_5 : case3RowOk ((2,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 2) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue2_5_5

theorem case3PortKey2_5_5 : decide (((2,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey2_5_5

theorem case3PortValues2Part5 : case3R2Part5.all case3RowOk = true := by
  simp only [case3R2Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_5_0, case3PortValue2_5_1, case3PortValue2_5_2, case3PortValue2_5_3, case3PortValue2_5_4, case3PortValue2_5_5]
#print axioms case3PortValues2Part5

theorem case3PortKeys2Part5 : case3R2Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_5_0, case3PortKey2_5_1, case3PortKey2_5_2, case3PortKey2_5_3, case3PortKey2_5_4, case3PortKey2_5_5, True.intro⟩
#print axioms case3PortKeys2Part5

theorem case3PortValues2 : case3R2.all case3RowOk = true := by
  simp only [case3R2, List.all_append, Bool.true_and, case3PortValues2Part0, case3PortValues2Part1, case3PortValues2Part2, case3PortValues2Part3, case3PortValues2Part4, case3PortValues2Part5]
#print axioms case3PortValues2

theorem case3PortKeys2 : case3R2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2, List.all_append, Bool.true_and, case3PortKeys2Part0, case3PortKeys2Part1, case3PortKeys2Part2, case3PortKeys2Part3, case3PortKeys2Part4, case3PortKeys2Part5]
#print axioms case3PortKeys2

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue3_0_0 : case3RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue3_0_0

theorem case3PortKey3_0_0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey3_0_0

theorem case3PortValue3_0_1 : case3RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue3_0_1

theorem case3PortKey3_0_1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey3_0_1

theorem case3PortValue3_0_2 : case3RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue3_0_2

theorem case3PortKey3_0_2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey3_0_2

theorem case3PortValue3_0_3 : case3RowOk ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue3_0_3

theorem case3PortKey3_0_3 : decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey3_0_3

theorem case3PortValue3_0_4 : case3RowOk ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue3_0_4

theorem case3PortKey3_0_4 : decide (((3,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey3_0_4

theorem case3PortValue3_0_5 : case3RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue3_0_5

theorem case3PortKey3_0_5 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey3_0_5

theorem case3PortValue3_0_6 : case3RowOk ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue3_0_6

theorem case3PortKey3_0_6 : decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey3_0_6

theorem case3PortValue3_0_7 : case3RowOk ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue3_0_7

theorem case3PortKey3_0_7 : decide (((3,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey3_0_7

theorem case3PortValues3Part0 : case3R3Part0.all case3RowOk = true := by
  simp only [case3R3Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_0_0, case3PortValue3_0_1, case3PortValue3_0_2, case3PortValue3_0_3, case3PortValue3_0_4, case3PortValue3_0_5, case3PortValue3_0_6, case3PortValue3_0_7]
#print axioms case3PortValues3Part0

theorem case3PortKeys3Part0 : case3R3Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_0_0, case3PortKey3_0_1, case3PortKey3_0_2, case3PortKey3_0_3, case3PortKey3_0_4, case3PortKey3_0_5, case3PortKey3_0_6, case3PortKey3_0_7, True.intro⟩
#print axioms case3PortKeys3Part0

theorem case3PortValue3_1_0 : case3RowOk ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue3_1_0

theorem case3PortKey3_1_0 : decide (((3,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey3_1_0

theorem case3PortValue3_1_1 : case3RowOk ((3,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue3_1_1

theorem case3PortKey3_1_1 : decide (((3,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey3_1_1

theorem case3PortValue3_1_2 : case3RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue3_1_2

theorem case3PortKey3_1_2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey3_1_2

theorem case3PortValue3_1_3 : case3RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue3_1_3

theorem case3PortKey3_1_3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey3_1_3

theorem case3PortValue3_1_4 : case3RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue3_1_4

theorem case3PortKey3_1_4 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey3_1_4

theorem case3PortValue3_1_5 : case3RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue3_1_5

theorem case3PortKey3_1_5 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey3_1_5

theorem case3PortValue3_1_6 : case3RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue3_1_6

theorem case3PortKey3_1_6 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey3_1_6

theorem case3PortValue3_1_7 : case3RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue3_1_7

theorem case3PortKey3_1_7 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey3_1_7

theorem case3PortValues3Part1 : case3R3Part1.all case3RowOk = true := by
  simp only [case3R3Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_1_0, case3PortValue3_1_1, case3PortValue3_1_2, case3PortValue3_1_3, case3PortValue3_1_4, case3PortValue3_1_5, case3PortValue3_1_6, case3PortValue3_1_7]
#print axioms case3PortValues3Part1

theorem case3PortKeys3Part1 : case3R3Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_1_0, case3PortKey3_1_1, case3PortKey3_1_2, case3PortKey3_1_3, case3PortKey3_1_4, case3PortKey3_1_5, case3PortKey3_1_6, case3PortKey3_1_7, True.intro⟩
#print axioms case3PortKeys3Part1

theorem case3PortValue3_2_0 : case3RowOk ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue3_2_0

theorem case3PortKey3_2_0 : decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey3_2_0

theorem case3PortValue3_2_1 : case3RowOk ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue3_2_1

theorem case3PortKey3_2_1 : decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey3_2_1

theorem case3PortValue3_2_2 : case3RowOk ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue3_2_2

theorem case3PortKey3_2_2 : decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey3_2_2

theorem case3PortValue3_2_3 : case3RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue3_2_3

theorem case3PortKey3_2_3 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey3_2_3

theorem case3PortValue3_2_4 : case3RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue3_2_4

theorem case3PortKey3_2_4 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey3_2_4

theorem case3PortValue3_2_5 : case3RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue3_2_5

theorem case3PortKey3_2_5 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey3_2_5

theorem case3PortValue3_2_6 : case3RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue3_2_6

theorem case3PortKey3_2_6 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey3_2_6

theorem case3PortValue3_2_7 : case3RowOk ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue3_2_7

theorem case3PortKey3_2_7 : decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey3_2_7

theorem case3PortValues3Part2 : case3R3Part2.all case3RowOk = true := by
  simp only [case3R3Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_2_0, case3PortValue3_2_1, case3PortValue3_2_2, case3PortValue3_2_3, case3PortValue3_2_4, case3PortValue3_2_5, case3PortValue3_2_6, case3PortValue3_2_7]
#print axioms case3PortValues3Part2

theorem case3PortKeys3Part2 : case3R3Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_2_0, case3PortKey3_2_1, case3PortKey3_2_2, case3PortKey3_2_3, case3PortKey3_2_4, case3PortKey3_2_5, case3PortKey3_2_6, case3PortKey3_2_7, True.intro⟩
#print axioms case3PortKeys3Part2

theorem case3PortValue3_3_0 : case3RowOk ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue3_3_0

theorem case3PortKey3_3_0 : decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey3_3_0

theorem case3PortValue3_3_1 : case3RowOk ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue3_3_1

theorem case3PortKey3_3_1 : decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey3_3_1

theorem case3PortValue3_3_2 : case3RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue3_3_2

theorem case3PortKey3_3_2 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey3_3_2

theorem case3PortValue3_3_3 : case3RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue3_3_3

theorem case3PortKey3_3_3 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey3_3_3

theorem case3PortValue3_3_4 : case3RowOk ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue3_3_4

theorem case3PortKey3_3_4 : decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey3_3_4

theorem case3PortValue3_3_5 : case3RowOk ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue3_3_5

theorem case3PortKey3_3_5 : decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey3_3_5

theorem case3PortValue3_3_6 : case3RowOk ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue3_3_6

theorem case3PortKey3_3_6 : decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey3_3_6

theorem case3PortValue3_3_7 : case3RowOk ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue3_3_7

theorem case3PortKey3_3_7 : decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey3_3_7

theorem case3PortValues3Part3 : case3R3Part3.all case3RowOk = true := by
  simp only [case3R3Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_3_0, case3PortValue3_3_1, case3PortValue3_3_2, case3PortValue3_3_3, case3PortValue3_3_4, case3PortValue3_3_5, case3PortValue3_3_6, case3PortValue3_3_7]
#print axioms case3PortValues3Part3

theorem case3PortKeys3Part3 : case3R3Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_3_0, case3PortKey3_3_1, case3PortKey3_3_2, case3PortKey3_3_3, case3PortKey3_3_4, case3PortKey3_3_5, case3PortKey3_3_6, case3PortKey3_3_7, True.intro⟩
#print axioms case3PortKeys3Part3

theorem case3PortValue3_4_0 : case3RowOk ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue3_4_0

theorem case3PortKey3_4_0 : decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey3_4_0

theorem case3PortValue3_4_1 : case3RowOk ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue3_4_1

theorem case3PortKey3_4_1 : decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey3_4_1

theorem case3PortValue3_4_2 : case3RowOk ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue3_4_2

theorem case3PortKey3_4_2 : decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey3_4_2

theorem case3PortValue3_4_3 : case3RowOk ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue3_4_3

theorem case3PortKey3_4_3 : decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey3_4_3

theorem case3PortValue3_4_4 : case3RowOk ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue3_4_4

theorem case3PortKey3_4_4 : decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey3_4_4

theorem case3PortValue3_4_5 : case3RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue3_4_5

theorem case3PortKey3_4_5 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey3_4_5

theorem case3PortValue3_4_6 : case3RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue3_4_6

theorem case3PortKey3_4_6 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey3_4_6

theorem case3PortValue3_4_7 : case3RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue3_4_7

theorem case3PortKey3_4_7 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey3_4_7

theorem case3PortValues3Part4 : case3R3Part4.all case3RowOk = true := by
  simp only [case3R3Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_4_0, case3PortValue3_4_1, case3PortValue3_4_2, case3PortValue3_4_3, case3PortValue3_4_4, case3PortValue3_4_5, case3PortValue3_4_6, case3PortValue3_4_7]
#print axioms case3PortValues3Part4

theorem case3PortKeys3Part4 : case3R3Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_4_0, case3PortKey3_4_1, case3PortKey3_4_2, case3PortKey3_4_3, case3PortKey3_4_4, case3PortKey3_4_5, case3PortKey3_4_6, case3PortKey3_4_7, True.intro⟩
#print axioms case3PortKeys3Part4

theorem case3PortValue3_5_0 : case3RowOk ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue3_5_0

theorem case3PortKey3_5_0 : decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey3_5_0

theorem case3PortValue3_5_1 : case3RowOk ((3,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry102.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup102]
  decide +kernel
#print axioms case3PortValue3_5_1

theorem case3PortKey3_5_1 : decide (((3,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey3_5_1

theorem case3PortValue3_5_2 : case3RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue3_5_2

theorem case3PortKey3_5_2 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey3_5_2

theorem case3PortValue3_5_3 : case3RowOk ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue3_5_3

theorem case3PortKey3_5_3 : decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey3_5_3

theorem case3PortValue3_5_4 : case3RowOk ((3,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry103.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup103]
  decide +kernel
#print axioms case3PortValue3_5_4

theorem case3PortKey3_5_4 : decide (((3,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey3_5_4

theorem case3PortValue3_5_5 : case3RowOk ((3,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry104.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup104]
  decide +kernel
#print axioms case3PortValue3_5_5

theorem case3PortKey3_5_5 : decide (((3,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey3_5_5

theorem case3PortValue3_5_6 : case3RowOk ((3,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry105.1)
    (case3LookupBlock case3BlockCache 3) = 0) = true
  rw [case3PortBLookup105]
  decide +kernel
#print axioms case3PortValue3_5_6

theorem case3PortKey3_5_6 : decide (((3,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey3_5_6

theorem case3PortValues3Part5 : case3R3Part5.all case3RowOk = true := by
  simp only [case3R3Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_5_0, case3PortValue3_5_1, case3PortValue3_5_2, case3PortValue3_5_3, case3PortValue3_5_4, case3PortValue3_5_5, case3PortValue3_5_6]
#print axioms case3PortValues3Part5

theorem case3PortKeys3Part5 : case3R3Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_5_0, case3PortKey3_5_1, case3PortKey3_5_2, case3PortKey3_5_3, case3PortKey3_5_4, case3PortKey3_5_5, case3PortKey3_5_6, True.intro⟩
#print axioms case3PortKeys3Part5

theorem case3PortValues3 : case3R3.all case3RowOk = true := by
  simp only [case3R3, List.all_append, Bool.true_and, case3PortValues3Part0, case3PortValues3Part1, case3PortValues3Part2, case3PortValues3Part3, case3PortValues3Part4, case3PortValues3Part5]
#print axioms case3PortValues3

theorem case3PortKeys3 : case3R3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3, List.all_append, Bool.true_and, case3PortKeys3Part0, case3PortKeys3Part1, case3PortKeys3Part2, case3PortKeys3Part3, case3PortKeys3Part4, case3PortKeys3Part5]
#print axioms case3PortKeys3

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue4_0_0 : case3RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue4_0_0

theorem case3PortKey4_0_0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey4_0_0

theorem case3PortValue4_0_1 : case3RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue4_0_1

theorem case3PortKey4_0_1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey4_0_1

theorem case3PortValue4_0_2 : case3RowOk ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue4_0_2

theorem case3PortKey4_0_2 : decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey4_0_2

theorem case3PortValue4_0_3 : case3RowOk ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue4_0_3

theorem case3PortKey4_0_3 : decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey4_0_3

theorem case3PortValue4_0_4 : case3RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue4_0_4

theorem case3PortKey4_0_4 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey4_0_4

theorem case3PortValue4_0_5 : case3RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue4_0_5

theorem case3PortKey4_0_5 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey4_0_5

theorem case3PortValue4_0_6 : case3RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue4_0_6

theorem case3PortKey4_0_6 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey4_0_6

theorem case3PortValue4_0_7 : case3RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue4_0_7

theorem case3PortKey4_0_7 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey4_0_7

theorem case3PortValues4Part0 : case3R4Part0.all case3RowOk = true := by
  simp only [case3R4Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_0_0, case3PortValue4_0_1, case3PortValue4_0_2, case3PortValue4_0_3, case3PortValue4_0_4, case3PortValue4_0_5, case3PortValue4_0_6, case3PortValue4_0_7]
#print axioms case3PortValues4Part0

theorem case3PortKeys4Part0 : case3R4Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_0_0, case3PortKey4_0_1, case3PortKey4_0_2, case3PortKey4_0_3, case3PortKey4_0_4, case3PortKey4_0_5, case3PortKey4_0_6, case3PortKey4_0_7, True.intro⟩
#print axioms case3PortKeys4Part0

theorem case3PortValue4_1_0 : case3RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue4_1_0

theorem case3PortKey4_1_0 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey4_1_0

theorem case3PortValue4_1_1 : case3RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue4_1_1

theorem case3PortKey4_1_1 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey4_1_1

theorem case3PortValue4_1_2 : case3RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue4_1_2

theorem case3PortKey4_1_2 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey4_1_2

theorem case3PortValue4_1_3 : case3RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue4_1_3

theorem case3PortKey4_1_3 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey4_1_3

theorem case3PortValue4_1_4 : case3RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue4_1_4

theorem case3PortKey4_1_4 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey4_1_4

theorem case3PortValue4_1_5 : case3RowOk ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry106.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup106]
  decide +kernel
#print axioms case3PortValue4_1_5

theorem case3PortKey4_1_5 : decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem106)
#print axioms case3PortKey4_1_5

theorem case3PortValue4_1_6 : case3RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue4_1_6

theorem case3PortKey4_1_6 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey4_1_6

theorem case3PortValue4_1_7 : case3RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue4_1_7

theorem case3PortKey4_1_7 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey4_1_7

theorem case3PortValues4Part1 : case3R4Part1.all case3RowOk = true := by
  simp only [case3R4Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_1_0, case3PortValue4_1_1, case3PortValue4_1_2, case3PortValue4_1_3, case3PortValue4_1_4, case3PortValue4_1_5, case3PortValue4_1_6, case3PortValue4_1_7]
#print axioms case3PortValues4Part1

theorem case3PortKeys4Part1 : case3R4Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_1_0, case3PortKey4_1_1, case3PortKey4_1_2, case3PortKey4_1_3, case3PortKey4_1_4, case3PortKey4_1_5, case3PortKey4_1_6, case3PortKey4_1_7, True.intro⟩
#print axioms case3PortKeys4Part1

theorem case3PortValue4_2_0 : case3RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue4_2_0

theorem case3PortKey4_2_0 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey4_2_0

theorem case3PortValue4_2_1 : case3RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue4_2_1

theorem case3PortKey4_2_1 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey4_2_1

theorem case3PortValue4_2_2 : case3RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue4_2_2

theorem case3PortKey4_2_2 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey4_2_2

theorem case3PortValue4_2_3 : case3RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue4_2_3

theorem case3PortKey4_2_3 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey4_2_3

theorem case3PortValue4_2_4 : case3RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue4_2_4

theorem case3PortKey4_2_4 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey4_2_4

theorem case3PortValue4_2_5 : case3RowOk ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry107.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup107]
  decide +kernel
#print axioms case3PortValue4_2_5

theorem case3PortKey4_2_5 : decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem107)
#print axioms case3PortKey4_2_5

theorem case3PortValue4_2_6 : case3RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue4_2_6

theorem case3PortKey4_2_6 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey4_2_6

theorem case3PortValue4_2_7 : case3RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue4_2_7

theorem case3PortKey4_2_7 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey4_2_7

theorem case3PortValues4Part2 : case3R4Part2.all case3RowOk = true := by
  simp only [case3R4Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_2_0, case3PortValue4_2_1, case3PortValue4_2_2, case3PortValue4_2_3, case3PortValue4_2_4, case3PortValue4_2_5, case3PortValue4_2_6, case3PortValue4_2_7]
#print axioms case3PortValues4Part2

theorem case3PortKeys4Part2 : case3R4Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_2_0, case3PortKey4_2_1, case3PortKey4_2_2, case3PortKey4_2_3, case3PortKey4_2_4, case3PortKey4_2_5, case3PortKey4_2_6, case3PortKey4_2_7, True.intro⟩
#print axioms case3PortKeys4Part2

theorem case3PortValue4_3_0 : case3RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue4_3_0

theorem case3PortKey4_3_0 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey4_3_0

theorem case3PortValue4_3_1 : case3RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue4_3_1

theorem case3PortKey4_3_1 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey4_3_1

theorem case3PortValue4_3_2 : case3RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue4_3_2

theorem case3PortKey4_3_2 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey4_3_2

theorem case3PortValue4_3_3 : case3RowOk ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry108.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup108]
  decide +kernel
#print axioms case3PortValue4_3_3

theorem case3PortKey4_3_3 : decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem108)
#print axioms case3PortKey4_3_3

theorem case3PortValue4_3_4 : case3RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue4_3_4

theorem case3PortKey4_3_4 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey4_3_4

theorem case3PortValue4_3_5 : case3RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue4_3_5

theorem case3PortKey4_3_5 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey4_3_5

theorem case3PortValue4_3_6 : case3RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue4_3_6

theorem case3PortKey4_3_6 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey4_3_6

theorem case3PortValue4_3_7 : case3RowOk ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry109.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup109]
  decide +kernel
#print axioms case3PortValue4_3_7

theorem case3PortKey4_3_7 : decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem109)
#print axioms case3PortKey4_3_7

theorem case3PortValues4Part3 : case3R4Part3.all case3RowOk = true := by
  simp only [case3R4Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_3_0, case3PortValue4_3_1, case3PortValue4_3_2, case3PortValue4_3_3, case3PortValue4_3_4, case3PortValue4_3_5, case3PortValue4_3_6, case3PortValue4_3_7]
#print axioms case3PortValues4Part3

theorem case3PortKeys4Part3 : case3R4Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_3_0, case3PortKey4_3_1, case3PortKey4_3_2, case3PortKey4_3_3, case3PortKey4_3_4, case3PortKey4_3_5, case3PortKey4_3_6, case3PortKey4_3_7, True.intro⟩
#print axioms case3PortKeys4Part3

theorem case3PortValue4_4_0 : case3RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue4_4_0

theorem case3PortKey4_4_0 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey4_4_0

theorem case3PortValue4_4_1 : case3RowOk ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry110.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup110]
  decide +kernel
#print axioms case3PortValue4_4_1

theorem case3PortKey4_4_1 : decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem110)
#print axioms case3PortKey4_4_1

theorem case3PortValue4_4_2 : case3RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue4_4_2

theorem case3PortKey4_4_2 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey4_4_2

theorem case3PortValue4_4_3 : case3RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue4_4_3

theorem case3PortKey4_4_3 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey4_4_3

theorem case3PortValue4_4_4 : case3RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry111.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup111]
  decide +kernel
#print axioms case3PortValue4_4_4

theorem case3PortKey4_4_4 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey4_4_4

theorem case3PortValue4_4_5 : case3RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry112.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup112]
  decide +kernel
#print axioms case3PortValue4_4_5

theorem case3PortKey4_4_5 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey4_4_5

theorem case3PortValue4_4_6 : case3RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry113.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup113]
  decide +kernel
#print axioms case3PortValue4_4_6

theorem case3PortKey4_4_6 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey4_4_6

theorem case3PortValue4_4_7 : case3RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry114.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup114]
  decide +kernel
#print axioms case3PortValue4_4_7

theorem case3PortKey4_4_7 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey4_4_7

theorem case3PortValues4Part4 : case3R4Part4.all case3RowOk = true := by
  simp only [case3R4Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_4_0, case3PortValue4_4_1, case3PortValue4_4_2, case3PortValue4_4_3, case3PortValue4_4_4, case3PortValue4_4_5, case3PortValue4_4_6, case3PortValue4_4_7]
#print axioms case3PortValues4Part4

theorem case3PortKeys4Part4 : case3R4Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_4_0, case3PortKey4_4_1, case3PortKey4_4_2, case3PortKey4_4_3, case3PortKey4_4_4, case3PortKey4_4_5, case3PortKey4_4_6, case3PortKey4_4_7, True.intro⟩
#print axioms case3PortKeys4Part4

theorem case3PortValue4_5_0 : case3RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue4_5_0

theorem case3PortKey4_5_0 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey4_5_0

theorem case3PortValue4_5_1 : case3RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue4_5_1

theorem case3PortKey4_5_1 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey4_5_1

theorem case3PortValue4_5_2 : case3RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue4_5_2

theorem case3PortKey4_5_2 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey4_5_2

theorem case3PortValue4_5_3 : case3RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue4_5_3

theorem case3PortKey4_5_3 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey4_5_3

theorem case3PortValue4_5_4 : case3RowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry102.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup102]
  decide +kernel
#print axioms case3PortValue4_5_4

theorem case3PortKey4_5_4 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey4_5_4

theorem case3PortValue4_5_5 : case3RowOk ((4,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry115.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup115]
  decide +kernel
#print axioms case3PortValue4_5_5

theorem case3PortKey4_5_5 : decide (((4,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem115)
#print axioms case3PortKey4_5_5

theorem case3PortValue4_5_6 : case3RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue4_5_6

theorem case3PortKey4_5_6 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey4_5_6

theorem case3PortValue4_5_7 : case3RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue4_5_7

theorem case3PortKey4_5_7 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey4_5_7

theorem case3PortValues4Part5 : case3R4Part5.all case3RowOk = true := by
  simp only [case3R4Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_5_0, case3PortValue4_5_1, case3PortValue4_5_2, case3PortValue4_5_3, case3PortValue4_5_4, case3PortValue4_5_5, case3PortValue4_5_6, case3PortValue4_5_7]
#print axioms case3PortValues4Part5

theorem case3PortKeys4Part5 : case3R4Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_5_0, case3PortKey4_5_1, case3PortKey4_5_2, case3PortKey4_5_3, case3PortKey4_5_4, case3PortKey4_5_5, case3PortKey4_5_6, case3PortKey4_5_7, True.intro⟩
#print axioms case3PortKeys4Part5

theorem case3PortValue4_6_0 : case3RowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry103.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup103]
  decide +kernel
#print axioms case3PortValue4_6_0

theorem case3PortKey4_6_0 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey4_6_0

theorem case3PortValue4_6_1 : case3RowOk ((4,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry116.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup116]
  decide +kernel
#print axioms case3PortValue4_6_1

theorem case3PortKey4_6_1 : decide (((4,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem116)
#print axioms case3PortKey4_6_1

theorem case3PortValue4_6_2 : case3RowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry104.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup104]
  decide +kernel
#print axioms case3PortValue4_6_2

theorem case3PortKey4_6_2 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey4_6_2

theorem case3PortValue4_6_3 : case3RowOk ((4,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry117.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup117]
  decide +kernel
#print axioms case3PortValue4_6_3

theorem case3PortKey4_6_3 : decide (((4,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem117)
#print axioms case3PortKey4_6_3

theorem case3PortValue4_6_4 : case3RowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry105.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup105]
  decide +kernel
#print axioms case3PortValue4_6_4

theorem case3PortKey4_6_4 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey4_6_4

theorem case3PortValue4_6_5 : case3RowOk ((4,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry118.1)
    (case3LookupBlock case3BlockCache 4) = 0) = true
  rw [case3PortBLookup118]
  decide +kernel
#print axioms case3PortValue4_6_5

theorem case3PortKey4_6_5 : decide (((4,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem118)
#print axioms case3PortKey4_6_5

theorem case3PortValues4Part6 : case3R4Part6.all case3RowOk = true := by
  simp only [case3R4Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_6_0, case3PortValue4_6_1, case3PortValue4_6_2, case3PortValue4_6_3, case3PortValue4_6_4, case3PortValue4_6_5]
#print axioms case3PortValues4Part6

theorem case3PortKeys4Part6 : case3R4Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_6_0, case3PortKey4_6_1, case3PortKey4_6_2, case3PortKey4_6_3, case3PortKey4_6_4, case3PortKey4_6_5, True.intro⟩
#print axioms case3PortKeys4Part6

theorem case3PortValues4 : case3R4.all case3RowOk = true := by
  simp only [case3R4, List.all_append, Bool.true_and, case3PortValues4Part0, case3PortValues4Part1, case3PortValues4Part2, case3PortValues4Part3, case3PortValues4Part4, case3PortValues4Part5, case3PortValues4Part6]
#print axioms case3PortValues4

theorem case3PortKeys4 : case3R4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4, List.all_append, Bool.true_and, case3PortKeys4Part0, case3PortKeys4Part1, case3PortKeys4Part2, case3PortKeys4Part3, case3PortKeys4Part4, case3PortKeys4Part5, case3PortKeys4Part6]
#print axioms case3PortKeys4

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue5_0_0 : case3RowOk ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue5_0_0

theorem case3PortKey5_0_0 : decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey5_0_0

theorem case3PortValue5_0_1 : case3RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue5_0_1

theorem case3PortKey5_0_1 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey5_0_1

theorem case3PortValue5_0_2 : case3RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue5_0_2

theorem case3PortKey5_0_2 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey5_0_2

theorem case3PortValue5_0_3 : case3RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue5_0_3

theorem case3PortKey5_0_3 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey5_0_3

theorem case3PortValue5_0_4 : case3RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue5_0_4

theorem case3PortKey5_0_4 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey5_0_4

theorem case3PortValue5_0_5 : case3RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue5_0_5

theorem case3PortKey5_0_5 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey5_0_5

theorem case3PortValue5_0_6 : case3RowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue5_0_6

theorem case3PortKey5_0_6 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey5_0_6

theorem case3PortValue5_0_7 : case3RowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue5_0_7

theorem case3PortKey5_0_7 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey5_0_7

theorem case3PortValues5Part0 : case3R5Part0.all case3RowOk = true := by
  simp only [case3R5Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_0_0, case3PortValue5_0_1, case3PortValue5_0_2, case3PortValue5_0_3, case3PortValue5_0_4, case3PortValue5_0_5, case3PortValue5_0_6, case3PortValue5_0_7]
#print axioms case3PortValues5Part0

theorem case3PortKeys5Part0 : case3R5Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_0_0, case3PortKey5_0_1, case3PortKey5_0_2, case3PortKey5_0_3, case3PortKey5_0_4, case3PortKey5_0_5, case3PortKey5_0_6, case3PortKey5_0_7, True.intro⟩
#print axioms case3PortKeys5Part0

theorem case3PortValue5_1_0 : case3RowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue5_1_0

theorem case3PortKey5_1_0 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey5_1_0

theorem case3PortValue5_1_1 : case3RowOk ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue5_1_1

theorem case3PortKey5_1_1 : decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey5_1_1

theorem case3PortValue5_1_2 : case3RowOk ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry106.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup106]
  decide +kernel
#print axioms case3PortValue5_1_2

theorem case3PortKey5_1_2 : decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem106)
#print axioms case3PortKey5_1_2

theorem case3PortValue5_1_3 : case3RowOk ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry119.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup119]
  decide +kernel
#print axioms case3PortValue5_1_3

theorem case3PortKey5_1_3 : decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem119)
#print axioms case3PortKey5_1_3

theorem case3PortValue5_1_4 : case3RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue5_1_4

theorem case3PortKey5_1_4 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey5_1_4

theorem case3PortValue5_1_5 : case3RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue5_1_5

theorem case3PortKey5_1_5 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey5_1_5

theorem case3PortValue5_1_6 : case3RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue5_1_6

theorem case3PortKey5_1_6 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey5_1_6

theorem case3PortValue5_1_7 : case3RowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue5_1_7

theorem case3PortKey5_1_7 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey5_1_7

theorem case3PortValues5Part1 : case3R5Part1.all case3RowOk = true := by
  simp only [case3R5Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_1_0, case3PortValue5_1_1, case3PortValue5_1_2, case3PortValue5_1_3, case3PortValue5_1_4, case3PortValue5_1_5, case3PortValue5_1_6, case3PortValue5_1_7]
#print axioms case3PortValues5Part1

theorem case3PortKeys5Part1 : case3R5Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_1_0, case3PortKey5_1_1, case3PortKey5_1_2, case3PortKey5_1_3, case3PortKey5_1_4, case3PortKey5_1_5, case3PortKey5_1_6, case3PortKey5_1_7, True.intro⟩
#print axioms case3PortKeys5Part1

theorem case3PortValue5_2_0 : case3RowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue5_2_0

theorem case3PortKey5_2_0 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey5_2_0

theorem case3PortValue5_2_1 : case3RowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue5_2_1

theorem case3PortKey5_2_1 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey5_2_1

theorem case3PortValue5_2_2 : case3RowOk ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue5_2_2

theorem case3PortKey5_2_2 : decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey5_2_2

theorem case3PortValue5_2_3 : case3RowOk ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry107.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup107]
  decide +kernel
#print axioms case3PortValue5_2_3

theorem case3PortKey5_2_3 : decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem107)
#print axioms case3PortKey5_2_3

theorem case3PortValue5_2_4 : case3RowOk ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry120.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup120]
  decide +kernel
#print axioms case3PortValue5_2_4

theorem case3PortKey5_2_4 : decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem120)
#print axioms case3PortKey5_2_4

theorem case3PortValue5_2_5 : case3RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue5_2_5

theorem case3PortKey5_2_5 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey5_2_5

theorem case3PortValue5_2_6 : case3RowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue5_2_6

theorem case3PortKey5_2_6 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey5_2_6

theorem case3PortValue5_2_7 : case3RowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue5_2_7

theorem case3PortKey5_2_7 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey5_2_7

theorem case3PortValues5Part2 : case3R5Part2.all case3RowOk = true := by
  simp only [case3R5Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_2_0, case3PortValue5_2_1, case3PortValue5_2_2, case3PortValue5_2_3, case3PortValue5_2_4, case3PortValue5_2_5, case3PortValue5_2_6, case3PortValue5_2_7]
#print axioms case3PortValues5Part2

theorem case3PortKeys5Part2 : case3R5Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_2_0, case3PortKey5_2_1, case3PortKey5_2_2, case3PortKey5_2_3, case3PortKey5_2_4, case3PortKey5_2_5, case3PortKey5_2_6, case3PortKey5_2_7, True.intro⟩
#print axioms case3PortKeys5Part2

theorem case3PortValue5_3_0 : case3RowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue5_3_0

theorem case3PortKey5_3_0 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey5_3_0

theorem case3PortValue5_3_1 : case3RowOk ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue5_3_1

theorem case3PortKey5_3_1 : decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey5_3_1

theorem case3PortValue5_3_2 : case3RowOk ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry108.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup108]
  decide +kernel
#print axioms case3PortValue5_3_2

theorem case3PortKey5_3_2 : decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem108)
#print axioms case3PortKey5_3_2

theorem case3PortValue5_3_3 : case3RowOk ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry121.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup121]
  decide +kernel
#print axioms case3PortValue5_3_3

theorem case3PortKey5_3_3 : decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem121)
#print axioms case3PortKey5_3_3

theorem case3PortValue5_3_4 : case3RowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue5_3_4

theorem case3PortKey5_3_4 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey5_3_4

theorem case3PortValue5_3_5 : case3RowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue5_3_5

theorem case3PortKey5_3_5 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey5_3_5

theorem case3PortValue5_3_6 : case3RowOk ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue5_3_6

theorem case3PortKey5_3_6 : decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey5_3_6

theorem case3PortValue5_3_7 : case3RowOk ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry109.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup109]
  decide +kernel
#print axioms case3PortValue5_3_7

theorem case3PortKey5_3_7 : decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem109)
#print axioms case3PortKey5_3_7

theorem case3PortValues5Part3 : case3R5Part3.all case3RowOk = true := by
  simp only [case3R5Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_3_0, case3PortValue5_3_1, case3PortValue5_3_2, case3PortValue5_3_3, case3PortValue5_3_4, case3PortValue5_3_5, case3PortValue5_3_6, case3PortValue5_3_7]
#print axioms case3PortValues5Part3

theorem case3PortKeys5Part3 : case3R5Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_3_0, case3PortKey5_3_1, case3PortKey5_3_2, case3PortKey5_3_3, case3PortKey5_3_4, case3PortKey5_3_5, case3PortKey5_3_6, case3PortKey5_3_7, True.intro⟩
#print axioms case3PortKeys5Part3

theorem case3PortValue5_4_0 : case3RowOk ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry122.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup122]
  decide +kernel
#print axioms case3PortValue5_4_0

theorem case3PortKey5_4_0 : decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem122)
#print axioms case3PortKey5_4_0

theorem case3PortValue5_4_1 : case3RowOk ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue5_4_1

theorem case3PortKey5_4_1 : decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey5_4_1

theorem case3PortValue5_4_2 : case3RowOk ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry110.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup110]
  decide +kernel
#print axioms case3PortValue5_4_2

theorem case3PortKey5_4_2 : decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem110)
#print axioms case3PortKey5_4_2

theorem case3PortValue5_4_3 : case3RowOk ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry123.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup123]
  decide +kernel
#print axioms case3PortValue5_4_3

theorem case3PortKey5_4_3 : decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem123)
#print axioms case3PortKey5_4_3

theorem case3PortValue5_4_4 : case3RowOk ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry124.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup124]
  decide +kernel
#print axioms case3PortValue5_4_4

theorem case3PortKey5_4_4 : decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem124)
#print axioms case3PortKey5_4_4

theorem case3PortValue5_4_5 : case3RowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue5_4_5

theorem case3PortKey5_4_5 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey5_4_5

theorem case3PortValue5_4_6 : case3RowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue5_4_6

theorem case3PortKey5_4_6 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey5_4_6

theorem case3PortValue5_4_7 : case3RowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry111.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup111]
  decide +kernel
#print axioms case3PortValue5_4_7

theorem case3PortKey5_4_7 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey5_4_7

theorem case3PortValues5Part4 : case3R5Part4.all case3RowOk = true := by
  simp only [case3R5Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_4_0, case3PortValue5_4_1, case3PortValue5_4_2, case3PortValue5_4_3, case3PortValue5_4_4, case3PortValue5_4_5, case3PortValue5_4_6, case3PortValue5_4_7]
#print axioms case3PortValues5Part4

theorem case3PortKeys5Part4 : case3R5Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_4_0, case3PortKey5_4_1, case3PortKey5_4_2, case3PortKey5_4_3, case3PortKey5_4_4, case3PortKey5_4_5, case3PortKey5_4_6, case3PortKey5_4_7, True.intro⟩
#print axioms case3PortKeys5Part4

theorem case3PortValue5_5_0 : case3RowOk ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry112.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup112]
  decide +kernel
#print axioms case3PortValue5_5_0

theorem case3PortKey5_5_0 : decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey5_5_0

theorem case3PortValue5_5_1 : case3RowOk ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry125.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup125]
  decide +kernel
#print axioms case3PortValue5_5_1

theorem case3PortKey5_5_1 : decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem125)
#print axioms case3PortKey5_5_1

theorem case3PortValue5_5_2 : case3RowOk ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry126.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup126]
  decide +kernel
#print axioms case3PortValue5_5_2

theorem case3PortKey5_5_2 : decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem126)
#print axioms case3PortKey5_5_2

theorem case3PortValue5_5_3 : case3RowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry113.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup113]
  decide +kernel
#print axioms case3PortValue5_5_3

theorem case3PortKey5_5_3 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey5_5_3

theorem case3PortValue5_5_4 : case3RowOk ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry114.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup114]
  decide +kernel
#print axioms case3PortValue5_5_4

theorem case3PortKey5_5_4 : decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey5_5_4

theorem case3PortValue5_5_5 : case3RowOk ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry127.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup127]
  decide +kernel
#print axioms case3PortValue5_5_5

theorem case3PortKey5_5_5 : decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem127)
#print axioms case3PortKey5_5_5

theorem case3PortValue5_5_6 : case3RowOk ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry128.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup128]
  decide +kernel
#print axioms case3PortValue5_5_6

theorem case3PortKey5_5_6 : decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem128)
#print axioms case3PortKey5_5_6

theorem case3PortValue5_5_7 : case3RowOk ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry129.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup129]
  decide +kernel
#print axioms case3PortValue5_5_7

theorem case3PortKey5_5_7 : decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem129)
#print axioms case3PortKey5_5_7

theorem case3PortValues5Part5 : case3R5Part5.all case3RowOk = true := by
  simp only [case3R5Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_5_0, case3PortValue5_5_1, case3PortValue5_5_2, case3PortValue5_5_3, case3PortValue5_5_4, case3PortValue5_5_5, case3PortValue5_5_6, case3PortValue5_5_7]
#print axioms case3PortValues5Part5

theorem case3PortKeys5Part5 : case3R5Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_5_0, case3PortKey5_5_1, case3PortKey5_5_2, case3PortKey5_5_3, case3PortKey5_5_4, case3PortKey5_5_5, case3PortKey5_5_6, case3PortKey5_5_7, True.intro⟩
#print axioms case3PortKeys5Part5

theorem case3PortValue5_6_0 : case3RowOk ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry130.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup130]
  decide +kernel
#print axioms case3PortValue5_6_0

theorem case3PortKey5_6_0 : decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem130)
#print axioms case3PortKey5_6_0

theorem case3PortValue5_6_1 : case3RowOk ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry131.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup131]
  decide +kernel
#print axioms case3PortValue5_6_1

theorem case3PortKey5_6_1 : decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem131)
#print axioms case3PortKey5_6_1

theorem case3PortValue5_6_2 : case3RowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue5_6_2

theorem case3PortKey5_6_2 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey5_6_2

theorem case3PortValue5_6_3 : case3RowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue5_6_3

theorem case3PortKey5_6_3 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey5_6_3

theorem case3PortValue5_6_4 : case3RowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue5_6_4

theorem case3PortKey5_6_4 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey5_6_4

theorem case3PortValue5_6_5 : case3RowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue5_6_5

theorem case3PortKey5_6_5 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey5_6_5

theorem case3PortValue5_6_6 : case3RowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry102.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup102]
  decide +kernel
#print axioms case3PortValue5_6_6

theorem case3PortKey5_6_6 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey5_6_6

theorem case3PortValue5_6_7 : case3RowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry115.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup115]
  decide +kernel
#print axioms case3PortValue5_6_7

theorem case3PortKey5_6_7 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem115)
#print axioms case3PortKey5_6_7

theorem case3PortValues5Part6 : case3R5Part6.all case3RowOk = true := by
  simp only [case3R5Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_6_0, case3PortValue5_6_1, case3PortValue5_6_2, case3PortValue5_6_3, case3PortValue5_6_4, case3PortValue5_6_5, case3PortValue5_6_6, case3PortValue5_6_7]
#print axioms case3PortValues5Part6

theorem case3PortKeys5Part6 : case3R5Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_6_0, case3PortKey5_6_1, case3PortKey5_6_2, case3PortKey5_6_3, case3PortKey5_6_4, case3PortKey5_6_5, case3PortKey5_6_6, case3PortKey5_6_7, True.intro⟩
#print axioms case3PortKeys5Part6

theorem case3PortValue5_7_0 : case3RowOk ((5,⟨1,1,2,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry132.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup132]
  decide +kernel
#print axioms case3PortValue5_7_0

theorem case3PortKey5_7_0 : decide (((5,⟨1,1,2,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem132)
#print axioms case3PortKey5_7_0

theorem case3PortValue5_7_1 : case3RowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue5_7_1

theorem case3PortKey5_7_1 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey5_7_1

theorem case3PortValue5_7_2 : case3RowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue5_7_2

theorem case3PortKey5_7_2 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey5_7_2

theorem case3PortValue5_7_3 : case3RowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry103.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup103]
  decide +kernel
#print axioms case3PortValue5_7_3

theorem case3PortKey5_7_3 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey5_7_3

theorem case3PortValue5_7_4 : case3RowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry116.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup116]
  decide +kernel
#print axioms case3PortValue5_7_4

theorem case3PortKey5_7_4 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem116)
#print axioms case3PortKey5_7_4

theorem case3PortValue5_7_5 : case3RowOk ((5,⟨1,1,2,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry133.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup133]
  decide +kernel
#print axioms case3PortValue5_7_5

theorem case3PortKey5_7_5 : decide (((5,⟨1,1,2,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem133)
#print axioms case3PortKey5_7_5

theorem case3PortValue5_7_6 : case3RowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry104.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup104]
  decide +kernel
#print axioms case3PortValue5_7_6

theorem case3PortKey5_7_6 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey5_7_6

theorem case3PortValue5_7_7 : case3RowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry117.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup117]
  decide +kernel
#print axioms case3PortValue5_7_7

theorem case3PortKey5_7_7 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem117)
#print axioms case3PortKey5_7_7

theorem case3PortValues5Part7 : case3R5Part7.all case3RowOk = true := by
  simp only [case3R5Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_7_0, case3PortValue5_7_1, case3PortValue5_7_2, case3PortValue5_7_3, case3PortValue5_7_4, case3PortValue5_7_5, case3PortValue5_7_6, case3PortValue5_7_7]
#print axioms case3PortValues5Part7

theorem case3PortKeys5Part7 : case3R5Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_7_0, case3PortKey5_7_1, case3PortKey5_7_2, case3PortKey5_7_3, case3PortKey5_7_4, case3PortKey5_7_5, case3PortKey5_7_6, case3PortKey5_7_7, True.intro⟩
#print axioms case3PortKeys5Part7

theorem case3PortValue5_8_0 : case3RowOk ((5,⟨1,1,2,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry134.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup134]
  decide +kernel
#print axioms case3PortValue5_8_0

theorem case3PortKey5_8_0 : decide (((5,⟨1,1,2,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem134)
#print axioms case3PortKey5_8_0

theorem case3PortValue5_8_1 : case3RowOk ((5,⟨1,1,2,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry135.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup135]
  decide +kernel
#print axioms case3PortValue5_8_1

theorem case3PortKey5_8_1 : decide (((5,⟨1,1,2,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem135)
#print axioms case3PortKey5_8_1

theorem case3PortValue5_8_2 : case3RowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry105.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup105]
  decide +kernel
#print axioms case3PortValue5_8_2

theorem case3PortKey5_8_2 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey5_8_2

theorem case3PortValue5_8_3 : case3RowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry118.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup118]
  decide +kernel
#print axioms case3PortValue5_8_3

theorem case3PortKey5_8_3 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem118)
#print axioms case3PortKey5_8_3

theorem case3PortValue5_8_4 : case3RowOk ((5,⟨1,1,3,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry136.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup136]
  decide +kernel
#print axioms case3PortValue5_8_4

theorem case3PortKey5_8_4 : decide (((5,⟨1,1,3,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem136)
#print axioms case3PortKey5_8_4

theorem case3PortValue5_8_5 : case3RowOk ((5,⟨1,1,3,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry137.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup137]
  decide +kernel
#print axioms case3PortValue5_8_5

theorem case3PortKey5_8_5 : decide (((5,⟨1,1,3,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem137)
#print axioms case3PortKey5_8_5

theorem case3PortValues5Part8 : case3R5Part8.all case3RowOk = true := by
  simp only [case3R5Part8, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_8_0, case3PortValue5_8_1, case3PortValue5_8_2, case3PortValue5_8_3, case3PortValue5_8_4, case3PortValue5_8_5]
#print axioms case3PortValues5Part8

theorem case3PortKeys5Part8 : case3R5Part8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_8_0, case3PortKey5_8_1, case3PortKey5_8_2, case3PortKey5_8_3, case3PortKey5_8_4, case3PortKey5_8_5, True.intro⟩
#print axioms case3PortKeys5Part8

theorem case3PortValues5 : case3R5.all case3RowOk = true := by
  simp only [case3R5, List.all_append, Bool.true_and, case3PortValues5Part0, case3PortValues5Part1, case3PortValues5Part2, case3PortValues5Part3, case3PortValues5Part4, case3PortValues5Part5, case3PortValues5Part6, case3PortValues5Part7, case3PortValues5Part8]
#print axioms case3PortValues5

theorem case3PortKeys5 : case3R5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5, List.all_append, Bool.true_and, case3PortKeys5Part0, case3PortKeys5Part1, case3PortKeys5Part2, case3PortKeys5Part3, case3PortKeys5Part4, case3PortKeys5Part5, case3PortKeys5Part6, case3PortKeys5Part7, case3PortKeys5Part8]
#print axioms case3PortKeys5

end Conjectures.Erdos.P931.FourThree
