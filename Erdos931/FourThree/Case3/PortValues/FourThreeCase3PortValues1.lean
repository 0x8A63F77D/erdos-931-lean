module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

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
