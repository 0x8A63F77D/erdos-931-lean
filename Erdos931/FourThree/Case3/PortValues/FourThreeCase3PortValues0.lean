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
