module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue6_0_0 : case3RowOk ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue6_0_0

theorem case3PortKey6_0_0 : decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey6_0_0

theorem case3PortValue6_0_1 : case3RowOk ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue6_0_1

theorem case3PortKey6_0_1 : decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey6_0_1

theorem case3PortValue6_0_2 : case3RowOk ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue6_0_2

theorem case3PortKey6_0_2 : decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey6_0_2

theorem case3PortValue6_0_3 : case3RowOk ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue6_0_3

theorem case3PortKey6_0_3 : decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey6_0_3

theorem case3PortValue6_0_4 : case3RowOk ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue6_0_4

theorem case3PortKey6_0_4 : decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey6_0_4

theorem case3PortValue6_0_5 : case3RowOk ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue6_0_5

theorem case3PortKey6_0_5 : decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey6_0_5

theorem case3PortValue6_0_6 : case3RowOk ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry6.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup6]
  decide +kernel
#print axioms case3PortValue6_0_6

theorem case3PortKey6_0_6 : decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey6_0_6

theorem case3PortValue6_0_7 : case3RowOk ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry7.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup7]
  decide +kernel
#print axioms case3PortValue6_0_7

theorem case3PortKey6_0_7 : decide (((6,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey6_0_7

theorem case3PortValues6Part0 : case3R6Part0.all case3RowOk = true := by
  simp only [case3R6Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_0_0, case3PortValue6_0_1, case3PortValue6_0_2, case3PortValue6_0_3, case3PortValue6_0_4, case3PortValue6_0_5, case3PortValue6_0_6, case3PortValue6_0_7]
#print axioms case3PortValues6Part0

theorem case3PortKeys6Part0 : case3R6Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_0_0, case3PortKey6_0_1, case3PortKey6_0_2, case3PortKey6_0_3, case3PortKey6_0_4, case3PortKey6_0_5, case3PortKey6_0_6, case3PortKey6_0_7, True.intro⟩
#print axioms case3PortKeys6Part0

theorem case3PortValue6_1_0 : case3RowOk ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry8.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup8]
  decide +kernel
#print axioms case3PortValue6_1_0

theorem case3PortKey6_1_0 : decide (((6,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem8)
#print axioms case3PortKey6_1_0

theorem case3PortValue6_1_1 : case3RowOk ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry9.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup9]
  decide +kernel
#print axioms case3PortValue6_1_1

theorem case3PortKey6_1_1 : decide (((6,⟨1,0,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem9)
#print axioms case3PortKey6_1_1

theorem case3PortValue6_1_2 : case3RowOk ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue6_1_2

theorem case3PortKey6_1_2 : decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey6_1_2

theorem case3PortValue6_1_3 : case3RowOk ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue6_1_3

theorem case3PortKey6_1_3 : decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey6_1_3

theorem case3PortValue6_1_4 : case3RowOk ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue6_1_4

theorem case3PortKey6_1_4 : decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey6_1_4

theorem case3PortValue6_1_5 : case3RowOk ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue6_1_5

theorem case3PortKey6_1_5 : decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey6_1_5

theorem case3PortValue6_1_6 : case3RowOk ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry15.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup15]
  decide +kernel
#print axioms case3PortValue6_1_6

theorem case3PortKey6_1_6 : decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey6_1_6

theorem case3PortValue6_1_7 : case3RowOk ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry16.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup16]
  decide +kernel
#print axioms case3PortValue6_1_7

theorem case3PortKey6_1_7 : decide (((6,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey6_1_7

theorem case3PortValues6Part1 : case3R6Part1.all case3RowOk = true := by
  simp only [case3R6Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_1_0, case3PortValue6_1_1, case3PortValue6_1_2, case3PortValue6_1_3, case3PortValue6_1_4, case3PortValue6_1_5, case3PortValue6_1_6, case3PortValue6_1_7]
#print axioms case3PortValues6Part1

theorem case3PortKeys6Part1 : case3R6Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_1_0, case3PortKey6_1_1, case3PortKey6_1_2, case3PortKey6_1_3, case3PortKey6_1_4, case3PortKey6_1_5, case3PortKey6_1_6, case3PortKey6_1_7, True.intro⟩
#print axioms case3PortKeys6Part1

theorem case3PortValue6_2_0 : case3RowOk ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry17.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup17]
  decide +kernel
#print axioms case3PortValue6_2_0

theorem case3PortKey6_2_0 : decide (((6,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem17)
#print axioms case3PortKey6_2_0

theorem case3PortValue6_2_1 : case3RowOk ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry18.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup18]
  decide +kernel
#print axioms case3PortValue6_2_1

theorem case3PortKey6_2_1 : decide (((6,⟨1,0,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem18)
#print axioms case3PortKey6_2_1

theorem case3PortValue6_2_2 : case3RowOk ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue6_2_2

theorem case3PortKey6_2_2 : decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey6_2_2

theorem case3PortValue6_2_3 : case3RowOk ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue6_2_3

theorem case3PortKey6_2_3 : decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey6_2_3

theorem case3PortValue6_2_4 : case3RowOk ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry22.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup22]
  decide +kernel
#print axioms case3PortValue6_2_4

theorem case3PortKey6_2_4 : decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey6_2_4

theorem case3PortValue6_2_5 : case3RowOk ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry23.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup23]
  decide +kernel
#print axioms case3PortValue6_2_5

theorem case3PortKey6_2_5 : decide (((6,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey6_2_5

theorem case3PortValue6_2_6 : case3RowOk ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry24.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup24]
  decide +kernel
#print axioms case3PortValue6_2_6

theorem case3PortKey6_2_6 : decide (((6,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem24)
#print axioms case3PortKey6_2_6

theorem case3PortValue6_2_7 : case3RowOk ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry25.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup25]
  decide +kernel
#print axioms case3PortValue6_2_7

theorem case3PortKey6_2_7 : decide (((6,⟨1,0,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem25)
#print axioms case3PortKey6_2_7

theorem case3PortValues6Part2 : case3R6Part2.all case3RowOk = true := by
  simp only [case3R6Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_2_0, case3PortValue6_2_1, case3PortValue6_2_2, case3PortValue6_2_3, case3PortValue6_2_4, case3PortValue6_2_5, case3PortValue6_2_6, case3PortValue6_2_7]
#print axioms case3PortValues6Part2

theorem case3PortKeys6Part2 : case3R6Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_2_0, case3PortKey6_2_1, case3PortKey6_2_2, case3PortKey6_2_3, case3PortKey6_2_4, case3PortKey6_2_5, case3PortKey6_2_6, case3PortKey6_2_7, True.intro⟩
#print axioms case3PortKeys6Part2

theorem case3PortValue6_3_0 : case3RowOk ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry27.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup27]
  decide +kernel
#print axioms case3PortValue6_3_0

theorem case3PortKey6_3_0 : decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey6_3_0

theorem case3PortValue6_3_1 : case3RowOk ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry28.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup28]
  decide +kernel
#print axioms case3PortValue6_3_1

theorem case3PortKey6_3_1 : decide (((6,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey6_3_1

theorem case3PortValue6_3_2 : case3RowOk ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry29.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup29]
  decide +kernel
#print axioms case3PortValue6_3_2

theorem case3PortKey6_3_2 : decide (((6,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem29)
#print axioms case3PortKey6_3_2

theorem case3PortValue6_3_3 : case3RowOk ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry30.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup30]
  decide +kernel
#print axioms case3PortValue6_3_3

theorem case3PortKey6_3_3 : decide (((6,⟨1,0,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem30)
#print axioms case3PortKey6_3_3

theorem case3PortValue6_3_4 : case3RowOk ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry32.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup32]
  decide +kernel
#print axioms case3PortValue6_3_4

theorem case3PortKey6_3_4 : decide (((6,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem32)
#print axioms case3PortKey6_3_4

theorem case3PortValue6_3_5 : case3RowOk ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry33.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup33]
  decide +kernel
#print axioms case3PortValue6_3_5

theorem case3PortKey6_3_5 : decide (((6,⟨1,0,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem33)
#print axioms case3PortKey6_3_5

theorem case3PortValue6_3_6 : case3RowOk ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry36.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup36]
  decide +kernel
#print axioms case3PortValue6_3_6

theorem case3PortKey6_3_6 : decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey6_3_6

theorem case3PortValue6_3_7 : case3RowOk ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry37.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup37]
  decide +kernel
#print axioms case3PortValue6_3_7

theorem case3PortKey6_3_7 : decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey6_3_7

theorem case3PortValues6Part3 : case3R6Part3.all case3RowOk = true := by
  simp only [case3R6Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_3_0, case3PortValue6_3_1, case3PortValue6_3_2, case3PortValue6_3_3, case3PortValue6_3_4, case3PortValue6_3_5, case3PortValue6_3_6, case3PortValue6_3_7]
#print axioms case3PortValues6Part3

theorem case3PortKeys6Part3 : case3R6Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_3_0, case3PortKey6_3_1, case3PortKey6_3_2, case3PortKey6_3_3, case3PortKey6_3_4, case3PortKey6_3_5, case3PortKey6_3_6, case3PortKey6_3_7, True.intro⟩
#print axioms case3PortKeys6Part3

theorem case3PortValue6_4_0 : case3RowOk ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry38.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup38]
  decide +kernel
#print axioms case3PortValue6_4_0

theorem case3PortKey6_4_0 : decide (((6,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem38)
#print axioms case3PortKey6_4_0

theorem case3PortValue6_4_1 : case3RowOk ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry39.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup39]
  decide +kernel
#print axioms case3PortValue6_4_1

theorem case3PortKey6_4_1 : decide (((6,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem39)
#print axioms case3PortKey6_4_1

theorem case3PortValue6_4_2 : case3RowOk ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry40.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup40]
  decide +kernel
#print axioms case3PortValue6_4_2

theorem case3PortKey6_4_2 : decide (((6,⟨1,0,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem40)
#print axioms case3PortKey6_4_2

theorem case3PortValue6_4_3 : case3RowOk ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry42.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup42]
  decide +kernel
#print axioms case3PortValue6_4_3

theorem case3PortKey6_4_3 : decide (((6,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem42)
#print axioms case3PortKey6_4_3

theorem case3PortValue6_4_4 : case3RowOk ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry43.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup43]
  decide +kernel
#print axioms case3PortValue6_4_4

theorem case3PortKey6_4_4 : decide (((6,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem43)
#print axioms case3PortKey6_4_4

theorem case3PortValue6_4_5 : case3RowOk ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry44.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup44]
  decide +kernel
#print axioms case3PortValue6_4_5

theorem case3PortKey6_4_5 : decide (((6,⟨1,0,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem44)
#print axioms case3PortKey6_4_5

theorem case3PortValue6_4_6 : case3RowOk ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry46.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup46]
  decide +kernel
#print axioms case3PortValue6_4_6

theorem case3PortKey6_4_6 : decide (((6,⟨1,0,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem46)
#print axioms case3PortKey6_4_6

theorem case3PortValue6_4_7 : case3RowOk ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue6_4_7

theorem case3PortKey6_4_7 : decide (((6,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey6_4_7

theorem case3PortValues6Part4 : case3R6Part4.all case3RowOk = true := by
  simp only [case3R6Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_4_0, case3PortValue6_4_1, case3PortValue6_4_2, case3PortValue6_4_3, case3PortValue6_4_4, case3PortValue6_4_5, case3PortValue6_4_6, case3PortValue6_4_7]
#print axioms case3PortValues6Part4

theorem case3PortKeys6Part4 : case3R6Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_4_0, case3PortKey6_4_1, case3PortKey6_4_2, case3PortKey6_4_3, case3PortKey6_4_4, case3PortKey6_4_5, case3PortKey6_4_6, case3PortKey6_4_7, True.intro⟩
#print axioms case3PortKeys6Part4

theorem case3PortValue6_5_0 : case3RowOk ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry50.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup50]
  decide +kernel
#print axioms case3PortValue6_5_0

theorem case3PortKey6_5_0 : decide (((6,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey6_5_0

theorem case3PortValue6_5_1 : case3RowOk ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry51.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup51]
  decide +kernel
#print axioms case3PortValue6_5_1

theorem case3PortKey6_5_1 : decide (((6,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey6_5_1

theorem case3PortValue6_5_2 : case3RowOk ((6,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry52.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup52]
  decide +kernel
#print axioms case3PortValue6_5_2

theorem case3PortKey6_5_2 : decide (((6,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem52)
#print axioms case3PortKey6_5_2

theorem case3PortValue6_5_3 : case3RowOk ((6,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry53.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup53]
  decide +kernel
#print axioms case3PortValue6_5_3

theorem case3PortKey6_5_3 : decide (((6,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem53)
#print axioms case3PortKey6_5_3

theorem case3PortValue6_5_4 : case3RowOk ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry56.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup56]
  decide +kernel
#print axioms case3PortValue6_5_4

theorem case3PortKey6_5_4 : decide (((6,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey6_5_4

theorem case3PortValue6_5_5 : case3RowOk ((6,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry57.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup57]
  decide +kernel
#print axioms case3PortValue6_5_5

theorem case3PortKey6_5_5 : decide (((6,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem57)
#print axioms case3PortKey6_5_5

theorem case3PortValue6_5_6 : case3RowOk ((6,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry58.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup58]
  decide +kernel
#print axioms case3PortValue6_5_6

theorem case3PortKey6_5_6 : decide (((6,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem58)
#print axioms case3PortKey6_5_6

theorem case3PortValue6_5_7 : case3RowOk ((6,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry61.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup61]
  decide +kernel
#print axioms case3PortValue6_5_7

theorem case3PortKey6_5_7 : decide (((6,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem61)
#print axioms case3PortKey6_5_7

theorem case3PortValues6Part5 : case3R6Part5.all case3RowOk = true := by
  simp only [case3R6Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_5_0, case3PortValue6_5_1, case3PortValue6_5_2, case3PortValue6_5_3, case3PortValue6_5_4, case3PortValue6_5_5, case3PortValue6_5_6, case3PortValue6_5_7]
#print axioms case3PortValues6Part5

theorem case3PortKeys6Part5 : case3R6Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_5_0, case3PortKey6_5_1, case3PortKey6_5_2, case3PortKey6_5_3, case3PortKey6_5_4, case3PortKey6_5_5, case3PortKey6_5_6, case3PortKey6_5_7, True.intro⟩
#print axioms case3PortKeys6Part5

theorem case3PortValue6_6_0 : case3RowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue6_6_0

theorem case3PortKey6_6_0 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey6_6_0

theorem case3PortValue6_6_1 : case3RowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue6_6_1

theorem case3PortKey6_6_1 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey6_6_1

theorem case3PortValue6_6_2 : case3RowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue6_6_2

theorem case3PortKey6_6_2 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey6_6_2

theorem case3PortValue6_6_3 : case3RowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue6_6_3

theorem case3PortKey6_6_3 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey6_6_3

theorem case3PortValue6_6_4 : case3RowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue6_6_4

theorem case3PortKey6_6_4 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey6_6_4

theorem case3PortValue6_6_5 : case3RowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue6_6_5

theorem case3PortKey6_6_5 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey6_6_5

theorem case3PortValue6_6_6 : case3RowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue6_6_6

theorem case3PortKey6_6_6 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey6_6_6

theorem case3PortValue6_6_7 : case3RowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue6_6_7

theorem case3PortKey6_6_7 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey6_6_7

theorem case3PortValues6Part6 : case3R6Part6.all case3RowOk = true := by
  simp only [case3R6Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_6_0, case3PortValue6_6_1, case3PortValue6_6_2, case3PortValue6_6_3, case3PortValue6_6_4, case3PortValue6_6_5, case3PortValue6_6_6, case3PortValue6_6_7]
#print axioms case3PortValues6Part6

theorem case3PortKeys6Part6 : case3R6Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_6_0, case3PortKey6_6_1, case3PortKey6_6_2, case3PortKey6_6_3, case3PortKey6_6_4, case3PortKey6_6_5, case3PortKey6_6_6, case3PortKey6_6_7, True.intro⟩
#print axioms case3PortKeys6Part6

theorem case3PortValue6_7_0 : case3RowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 6) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue6_7_0

theorem case3PortKey6_7_0 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey6_7_0

theorem case3PortValues6Part7 : case3R6Part7.all case3RowOk = true := by
  simp only [case3R6Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue6_7_0]
#print axioms case3PortValues6Part7

theorem case3PortKeys6Part7 : case3R6Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey6_7_0, True.intro⟩
#print axioms case3PortKeys6Part7

theorem case3PortValues6 : case3R6.all case3RowOk = true := by
  simp only [case3R6, List.all_append, Bool.true_and, case3PortValues6Part0, case3PortValues6Part1, case3PortValues6Part2, case3PortValues6Part3, case3PortValues6Part4, case3PortValues6Part5, case3PortValues6Part6, case3PortValues6Part7]
#print axioms case3PortValues6

theorem case3PortKeys6 : case3R6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R6, List.all_append, Bool.true_and, case3PortKeys6Part0, case3PortKeys6Part1, case3PortKeys6Part2, case3PortKeys6Part3, case3PortKeys6Part4, case3PortKeys6Part5, case3PortKeys6Part6, case3PortKeys6Part7]
#print axioms case3PortKeys6

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue7_0_0 : case3RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue7_0_0

theorem case3PortKey7_0_0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey7_0_0

theorem case3PortValue7_0_1 : case3RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue7_0_1

theorem case3PortKey7_0_1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey7_0_1

theorem case3PortValue7_0_2 : case3RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue7_0_2

theorem case3PortKey7_0_2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey7_0_2

theorem case3PortValue7_0_3 : case3RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue7_0_3

theorem case3PortKey7_0_3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey7_0_3

theorem case3PortValue7_0_4 : case3RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue7_0_4

theorem case3PortKey7_0_4 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey7_0_4

theorem case3PortValue7_0_5 : case3RowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue7_0_5

theorem case3PortKey7_0_5 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey7_0_5

theorem case3PortValue7_0_6 : case3RowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry6.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup6]
  decide +kernel
#print axioms case3PortValue7_0_6

theorem case3PortKey7_0_6 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey7_0_6

theorem case3PortValue7_0_7 : case3RowOk ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry7.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup7]
  decide +kernel
#print axioms case3PortValue7_0_7

theorem case3PortKey7_0_7 : decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey7_0_7

theorem case3PortValues7Part0 : case3R7Part0.all case3RowOk = true := by
  simp only [case3R7Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue7_0_0, case3PortValue7_0_1, case3PortValue7_0_2, case3PortValue7_0_3, case3PortValue7_0_4, case3PortValue7_0_5, case3PortValue7_0_6, case3PortValue7_0_7]
#print axioms case3PortValues7Part0

theorem case3PortKeys7Part0 : case3R7Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R7Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey7_0_0, case3PortKey7_0_1, case3PortKey7_0_2, case3PortKey7_0_3, case3PortKey7_0_4, case3PortKey7_0_5, case3PortKey7_0_6, case3PortKey7_0_7, True.intro⟩
#print axioms case3PortKeys7Part0

theorem case3PortValue7_1_0 : case3RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue7_1_0

theorem case3PortKey7_1_0 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey7_1_0

theorem case3PortValue7_1_1 : case3RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue7_1_1

theorem case3PortKey7_1_1 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey7_1_1

theorem case3PortValue7_1_2 : case3RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue7_1_2

theorem case3PortKey7_1_2 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey7_1_2

theorem case3PortValue7_1_3 : case3RowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue7_1_3

theorem case3PortKey7_1_3 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey7_1_3

theorem case3PortValue7_1_4 : case3RowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry15.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup15]
  decide +kernel
#print axioms case3PortValue7_1_4

theorem case3PortKey7_1_4 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey7_1_4

theorem case3PortValue7_1_5 : case3RowOk ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry16.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup16]
  decide +kernel
#print axioms case3PortValue7_1_5

theorem case3PortKey7_1_5 : decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey7_1_5

theorem case3PortValue7_1_6 : case3RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue7_1_6

theorem case3PortKey7_1_6 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey7_1_6

theorem case3PortValue7_1_7 : case3RowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue7_1_7

theorem case3PortKey7_1_7 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey7_1_7

theorem case3PortValues7Part1 : case3R7Part1.all case3RowOk = true := by
  simp only [case3R7Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue7_1_0, case3PortValue7_1_1, case3PortValue7_1_2, case3PortValue7_1_3, case3PortValue7_1_4, case3PortValue7_1_5, case3PortValue7_1_6, case3PortValue7_1_7]
#print axioms case3PortValues7Part1

theorem case3PortKeys7Part1 : case3R7Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R7Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey7_1_0, case3PortKey7_1_1, case3PortKey7_1_2, case3PortKey7_1_3, case3PortKey7_1_4, case3PortKey7_1_5, case3PortKey7_1_6, case3PortKey7_1_7, True.intro⟩
#print axioms case3PortKeys7Part1

theorem case3PortValue7_2_0 : case3RowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry22.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup22]
  decide +kernel
#print axioms case3PortValue7_2_0

theorem case3PortKey7_2_0 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey7_2_0

theorem case3PortValue7_2_1 : case3RowOk ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry23.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup23]
  decide +kernel
#print axioms case3PortValue7_2_1

theorem case3PortKey7_2_1 : decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey7_2_1

theorem case3PortValue7_2_2 : case3RowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry27.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup27]
  decide +kernel
#print axioms case3PortValue7_2_2

theorem case3PortKey7_2_2 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey7_2_2

theorem case3PortValue7_2_3 : case3RowOk ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry28.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup28]
  decide +kernel
#print axioms case3PortValue7_2_3

theorem case3PortKey7_2_3 : decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey7_2_3

theorem case3PortValue7_2_4 : case3RowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry36.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup36]
  decide +kernel
#print axioms case3PortValue7_2_4

theorem case3PortKey7_2_4 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey7_2_4

theorem case3PortValue7_2_5 : case3RowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue7_2_5

theorem case3PortKey7_2_5 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey7_2_5

theorem case3PortValue7_2_6 : case3RowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry50.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup50]
  decide +kernel
#print axioms case3PortValue7_2_6

theorem case3PortKey7_2_6 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey7_2_6

theorem case3PortValue7_2_7 : case3RowOk ((7,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry51.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup51]
  decide +kernel
#print axioms case3PortValue7_2_7

theorem case3PortKey7_2_7 : decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey7_2_7

theorem case3PortValues7Part2 : case3R7Part2.all case3RowOk = true := by
  simp only [case3R7Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue7_2_0, case3PortValue7_2_1, case3PortValue7_2_2, case3PortValue7_2_3, case3PortValue7_2_4, case3PortValue7_2_5, case3PortValue7_2_6, case3PortValue7_2_7]
#print axioms case3PortValues7Part2

theorem case3PortKeys7Part2 : case3R7Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R7Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey7_2_0, case3PortKey7_2_1, case3PortKey7_2_2, case3PortKey7_2_3, case3PortKey7_2_4, case3PortKey7_2_5, case3PortKey7_2_6, case3PortKey7_2_7, True.intro⟩
#print axioms case3PortKeys7Part2

theorem case3PortValue7_3_0 : case3RowOk ((7,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry56.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup56]
  decide +kernel
#print axioms case3PortValue7_3_0

theorem case3PortKey7_3_0 : decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey7_3_0

theorem case3PortValue7_3_1 : case3RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue7_3_1

theorem case3PortKey7_3_1 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey7_3_1

theorem case3PortValue7_3_2 : case3RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue7_3_2

theorem case3PortKey7_3_2 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey7_3_2

theorem case3PortValue7_3_3 : case3RowOk ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue7_3_3

theorem case3PortKey7_3_3 : decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey7_3_3

theorem case3PortValue7_3_4 : case3RowOk ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue7_3_4

theorem case3PortKey7_3_4 : decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey7_3_4

theorem case3PortValue7_3_5 : case3RowOk ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue7_3_5

theorem case3PortKey7_3_5 : decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey7_3_5

theorem case3PortValue7_3_6 : case3RowOk ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue7_3_6

theorem case3PortKey7_3_6 : decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey7_3_6

theorem case3PortValue7_3_7 : case3RowOk ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue7_3_7

theorem case3PortKey7_3_7 : decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey7_3_7

theorem case3PortValues7Part3 : case3R7Part3.all case3RowOk = true := by
  simp only [case3R7Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue7_3_0, case3PortValue7_3_1, case3PortValue7_3_2, case3PortValue7_3_3, case3PortValue7_3_4, case3PortValue7_3_5, case3PortValue7_3_6, case3PortValue7_3_7]
#print axioms case3PortValues7Part3

theorem case3PortKeys7Part3 : case3R7Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R7Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey7_3_0, case3PortKey7_3_1, case3PortKey7_3_2, case3PortKey7_3_3, case3PortKey7_3_4, case3PortKey7_3_5, case3PortKey7_3_6, case3PortKey7_3_7, True.intro⟩
#print axioms case3PortKeys7Part3

theorem case3PortValue7_4_0 : case3RowOk ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue7_4_0

theorem case3PortKey7_4_0 : decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey7_4_0

theorem case3PortValue7_4_1 : case3RowOk ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue7_4_1

theorem case3PortKey7_4_1 : decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey7_4_1

theorem case3PortValue7_4_2 : case3RowOk ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue7_4_2

theorem case3PortKey7_4_2 : decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey7_4_2

theorem case3PortValue7_4_3 : case3RowOk ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue7_4_3

theorem case3PortKey7_4_3 : decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey7_4_3

theorem case3PortValue7_4_4 : case3RowOk ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue7_4_4

theorem case3PortKey7_4_4 : decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey7_4_4

theorem case3PortValue7_4_5 : case3RowOk ((7,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 7) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue7_4_5

theorem case3PortKey7_4_5 : decide (((7,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey7_4_5

theorem case3PortValues7Part4 : case3R7Part4.all case3RowOk = true := by
  simp only [case3R7Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue7_4_0, case3PortValue7_4_1, case3PortValue7_4_2, case3PortValue7_4_3, case3PortValue7_4_4, case3PortValue7_4_5]
#print axioms case3PortValues7Part4

theorem case3PortKeys7Part4 : case3R7Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R7Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey7_4_0, case3PortKey7_4_1, case3PortKey7_4_2, case3PortKey7_4_3, case3PortKey7_4_4, case3PortKey7_4_5, True.intro⟩
#print axioms case3PortKeys7Part4

theorem case3PortValues7 : case3R7.all case3RowOk = true := by
  simp only [case3R7, List.all_append, Bool.true_and, case3PortValues7Part0, case3PortValues7Part1, case3PortValues7Part2, case3PortValues7Part3, case3PortValues7Part4]
#print axioms case3PortValues7

theorem case3PortKeys7 : case3R7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R7, List.all_append, Bool.true_and, case3PortKeys7Part0, case3PortKeys7Part1, case3PortKeys7Part2, case3PortKeys7Part3, case3PortKeys7Part4]
#print axioms case3PortKeys7

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue8_0_0 : case3RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue8_0_0

theorem case3PortKey8_0_0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey8_0_0

theorem case3PortValue8_0_1 : case3RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue8_0_1

theorem case3PortKey8_0_1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey8_0_1

theorem case3PortValue8_0_2 : case3RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue8_0_2

theorem case3PortKey8_0_2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey8_0_2

theorem case3PortValue8_0_3 : case3RowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue8_0_3

theorem case3PortKey8_0_3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey8_0_3

theorem case3PortValue8_0_4 : case3RowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue8_0_4

theorem case3PortKey8_0_4 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey8_0_4

theorem case3PortValue8_0_5 : case3RowOk ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue8_0_5

theorem case3PortKey8_0_5 : decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey8_0_5

theorem case3PortValue8_0_6 : case3RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue8_0_6

theorem case3PortKey8_0_6 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey8_0_6

theorem case3PortValue8_0_7 : case3RowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue8_0_7

theorem case3PortKey8_0_7 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey8_0_7

theorem case3PortValues8Part0 : case3R8Part0.all case3RowOk = true := by
  simp only [case3R8Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue8_0_0, case3PortValue8_0_1, case3PortValue8_0_2, case3PortValue8_0_3, case3PortValue8_0_4, case3PortValue8_0_5, case3PortValue8_0_6, case3PortValue8_0_7]
#print axioms case3PortValues8Part0

theorem case3PortKeys8Part0 : case3R8Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R8Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey8_0_0, case3PortKey8_0_1, case3PortKey8_0_2, case3PortKey8_0_3, case3PortKey8_0_4, case3PortKey8_0_5, case3PortKey8_0_6, case3PortKey8_0_7, True.intro⟩
#print axioms case3PortKeys8Part0

theorem case3PortValue8_1_0 : case3RowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue8_1_0

theorem case3PortKey8_1_0 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey8_1_0

theorem case3PortValue8_1_1 : case3RowOk ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue8_1_1

theorem case3PortKey8_1_1 : decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey8_1_1

theorem case3PortValue8_1_2 : case3RowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue8_1_2

theorem case3PortKey8_1_2 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey8_1_2

theorem case3PortValue8_1_3 : case3RowOk ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue8_1_3

theorem case3PortKey8_1_3 : decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey8_1_3

theorem case3PortValue8_1_4 : case3RowOk ((8,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue8_1_4

theorem case3PortKey8_1_4 : decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey8_1_4

theorem case3PortValue8_1_5 : case3RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue8_1_5

theorem case3PortKey8_1_5 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey8_1_5

theorem case3PortValue8_1_6 : case3RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue8_1_6

theorem case3PortKey8_1_6 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey8_1_6

theorem case3PortValue8_1_7 : case3RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue8_1_7

theorem case3PortKey8_1_7 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey8_1_7

theorem case3PortValues8Part1 : case3R8Part1.all case3RowOk = true := by
  simp only [case3R8Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue8_1_0, case3PortValue8_1_1, case3PortValue8_1_2, case3PortValue8_1_3, case3PortValue8_1_4, case3PortValue8_1_5, case3PortValue8_1_6, case3PortValue8_1_7]
#print axioms case3PortValues8Part1

theorem case3PortKeys8Part1 : case3R8Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R8Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey8_1_0, case3PortKey8_1_1, case3PortKey8_1_2, case3PortKey8_1_3, case3PortKey8_1_4, case3PortKey8_1_5, case3PortKey8_1_6, case3PortKey8_1_7, True.intro⟩
#print axioms case3PortKeys8Part1

theorem case3PortValue8_2_0 : case3RowOk ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue8_2_0

theorem case3PortKey8_2_0 : decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey8_2_0

theorem case3PortValue8_2_1 : case3RowOk ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue8_2_1

theorem case3PortKey8_2_1 : decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey8_2_1

theorem case3PortValue8_2_2 : case3RowOk ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue8_2_2

theorem case3PortKey8_2_2 : decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey8_2_2

theorem case3PortValue8_2_3 : case3RowOk ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue8_2_3

theorem case3PortKey8_2_3 : decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey8_2_3

theorem case3PortValue8_2_4 : case3RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue8_2_4

theorem case3PortKey8_2_4 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey8_2_4

theorem case3PortValue8_2_5 : case3RowOk ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue8_2_5

theorem case3PortKey8_2_5 : decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey8_2_5

theorem case3PortValue8_2_6 : case3RowOk ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue8_2_6

theorem case3PortKey8_2_6 : decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey8_2_6

theorem case3PortValue8_2_7 : case3RowOk ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue8_2_7

theorem case3PortKey8_2_7 : decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey8_2_7

theorem case3PortValues8Part2 : case3R8Part2.all case3RowOk = true := by
  simp only [case3R8Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue8_2_0, case3PortValue8_2_1, case3PortValue8_2_2, case3PortValue8_2_3, case3PortValue8_2_4, case3PortValue8_2_5, case3PortValue8_2_6, case3PortValue8_2_7]
#print axioms case3PortValues8Part2

theorem case3PortKeys8Part2 : case3R8Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R8Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey8_2_0, case3PortKey8_2_1, case3PortKey8_2_2, case3PortKey8_2_3, case3PortKey8_2_4, case3PortKey8_2_5, case3PortKey8_2_6, case3PortKey8_2_7, True.intro⟩
#print axioms case3PortKeys8Part2

theorem case3PortValue8_3_0 : case3RowOk ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue8_3_0

theorem case3PortKey8_3_0 : decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey8_3_0

theorem case3PortValue8_3_1 : case3RowOk ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue8_3_1

theorem case3PortKey8_3_1 : decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey8_3_1

theorem case3PortValue8_3_2 : case3RowOk ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue8_3_2

theorem case3PortKey8_3_2 : decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey8_3_2

theorem case3PortValue8_3_3 : case3RowOk ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue8_3_3

theorem case3PortKey8_3_3 : decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey8_3_3

theorem case3PortValue8_3_4 : case3RowOk ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue8_3_4

theorem case3PortKey8_3_4 : decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey8_3_4

theorem case3PortValue8_3_5 : case3RowOk ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue8_3_5

theorem case3PortKey8_3_5 : decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey8_3_5

theorem case3PortValue8_3_6 : case3RowOk ((8,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 8) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue8_3_6

theorem case3PortKey8_3_6 : decide (((8,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey8_3_6

theorem case3PortValues8Part3 : case3R8Part3.all case3RowOk = true := by
  simp only [case3R8Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue8_3_0, case3PortValue8_3_1, case3PortValue8_3_2, case3PortValue8_3_3, case3PortValue8_3_4, case3PortValue8_3_5, case3PortValue8_3_6]
#print axioms case3PortValues8Part3

theorem case3PortKeys8Part3 : case3R8Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R8Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey8_3_0, case3PortKey8_3_1, case3PortKey8_3_2, case3PortKey8_3_3, case3PortKey8_3_4, case3PortKey8_3_5, case3PortKey8_3_6, True.intro⟩
#print axioms case3PortKeys8Part3

theorem case3PortValues8 : case3R8.all case3RowOk = true := by
  simp only [case3R8, List.all_append, Bool.true_and, case3PortValues8Part0, case3PortValues8Part1, case3PortValues8Part2, case3PortValues8Part3]
#print axioms case3PortValues8

theorem case3PortKeys8 : case3R8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R8, List.all_append, Bool.true_and, case3PortKeys8Part0, case3PortKeys8Part1, case3PortKeys8Part2, case3PortKeys8Part3]
#print axioms case3PortKeys8

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue9_0_0 : case3RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue9_0_0

theorem case3PortKey9_0_0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey9_0_0

theorem case3PortValue9_0_1 : case3RowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue9_0_1

theorem case3PortKey9_0_1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey9_0_1

theorem case3PortValue9_0_2 : case3RowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue9_0_2

theorem case3PortKey9_0_2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey9_0_2

theorem case3PortValue9_0_3 : case3RowOk ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue9_0_3

theorem case3PortKey9_0_3 : decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey9_0_3

theorem case3PortValue9_0_4 : case3RowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue9_0_4

theorem case3PortKey9_0_4 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey9_0_4

theorem case3PortValue9_0_5 : case3RowOk ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue9_0_5

theorem case3PortKey9_0_5 : decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey9_0_5

theorem case3PortValue9_0_6 : case3RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue9_0_6

theorem case3PortKey9_0_6 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey9_0_6

theorem case3PortValue9_0_7 : case3RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue9_0_7

theorem case3PortKey9_0_7 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey9_0_7

theorem case3PortValues9Part0 : case3R9Part0.all case3RowOk = true := by
  simp only [case3R9Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue9_0_0, case3PortValue9_0_1, case3PortValue9_0_2, case3PortValue9_0_3, case3PortValue9_0_4, case3PortValue9_0_5, case3PortValue9_0_6, case3PortValue9_0_7]
#print axioms case3PortValues9Part0

theorem case3PortKeys9Part0 : case3R9Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R9Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey9_0_0, case3PortKey9_0_1, case3PortKey9_0_2, case3PortKey9_0_3, case3PortKey9_0_4, case3PortKey9_0_5, case3PortKey9_0_6, case3PortKey9_0_7, True.intro⟩
#print axioms case3PortKeys9Part0

theorem case3PortValue9_1_0 : case3RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue9_1_0

theorem case3PortKey9_1_0 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey9_1_0

theorem case3PortValue9_1_1 : case3RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue9_1_1

theorem case3PortKey9_1_1 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey9_1_1

theorem case3PortValue9_1_2 : case3RowOk ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue9_1_2

theorem case3PortKey9_1_2 : decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey9_1_2

theorem case3PortValue9_1_3 : case3RowOk ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue9_1_3

theorem case3PortKey9_1_3 : decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey9_1_3

theorem case3PortValue9_1_4 : case3RowOk ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue9_1_4

theorem case3PortKey9_1_4 : decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey9_1_4

theorem case3PortValue9_1_5 : case3RowOk ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue9_1_5

theorem case3PortKey9_1_5 : decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey9_1_5

theorem case3PortValue9_1_6 : case3RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue9_1_6

theorem case3PortKey9_1_6 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey9_1_6

theorem case3PortValue9_1_7 : case3RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue9_1_7

theorem case3PortKey9_1_7 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey9_1_7

theorem case3PortValues9Part1 : case3R9Part1.all case3RowOk = true := by
  simp only [case3R9Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue9_1_0, case3PortValue9_1_1, case3PortValue9_1_2, case3PortValue9_1_3, case3PortValue9_1_4, case3PortValue9_1_5, case3PortValue9_1_6, case3PortValue9_1_7]
#print axioms case3PortValues9Part1

theorem case3PortKeys9Part1 : case3R9Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R9Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey9_1_0, case3PortKey9_1_1, case3PortKey9_1_2, case3PortKey9_1_3, case3PortKey9_1_4, case3PortKey9_1_5, case3PortKey9_1_6, case3PortKey9_1_7, True.intro⟩
#print axioms case3PortKeys9Part1

theorem case3PortValue9_2_0 : case3RowOk ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue9_2_0

theorem case3PortKey9_2_0 : decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey9_2_0

theorem case3PortValue9_2_1 : case3RowOk ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue9_2_1

theorem case3PortKey9_2_1 : decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey9_2_1

theorem case3PortValue9_2_2 : case3RowOk ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue9_2_2

theorem case3PortKey9_2_2 : decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey9_2_2

theorem case3PortValue9_2_3 : case3RowOk ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue9_2_3

theorem case3PortKey9_2_3 : decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey9_2_3

theorem case3PortValue9_2_4 : case3RowOk ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue9_2_4

theorem case3PortKey9_2_4 : decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey9_2_4

theorem case3PortValue9_2_5 : case3RowOk ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue9_2_5

theorem case3PortKey9_2_5 : decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey9_2_5

theorem case3PortValue9_2_6 : case3RowOk ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue9_2_6

theorem case3PortKey9_2_6 : decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey9_2_6

theorem case3PortValue9_2_7 : case3RowOk ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue9_2_7

theorem case3PortKey9_2_7 : decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey9_2_7

theorem case3PortValues9Part2 : case3R9Part2.all case3RowOk = true := by
  simp only [case3R9Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue9_2_0, case3PortValue9_2_1, case3PortValue9_2_2, case3PortValue9_2_3, case3PortValue9_2_4, case3PortValue9_2_5, case3PortValue9_2_6, case3PortValue9_2_7]
#print axioms case3PortValues9Part2

theorem case3PortKeys9Part2 : case3R9Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R9Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey9_2_0, case3PortKey9_2_1, case3PortKey9_2_2, case3PortKey9_2_3, case3PortKey9_2_4, case3PortKey9_2_5, case3PortKey9_2_6, case3PortKey9_2_7, True.intro⟩
#print axioms case3PortKeys9Part2

theorem case3PortValue9_3_0 : case3RowOk ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue9_3_0

theorem case3PortKey9_3_0 : decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey9_3_0

theorem case3PortValue9_3_1 : case3RowOk ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue9_3_1

theorem case3PortKey9_3_1 : decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey9_3_1

theorem case3PortValue9_3_2 : case3RowOk ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue9_3_2

theorem case3PortKey9_3_2 : decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey9_3_2

theorem case3PortValue9_3_3 : case3RowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue9_3_3

theorem case3PortKey9_3_3 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey9_3_3

theorem case3PortValue9_3_4 : case3RowOk ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue9_3_4

theorem case3PortKey9_3_4 : decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey9_3_4

theorem case3PortValue9_3_5 : case3RowOk ((9,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue9_3_5

theorem case3PortKey9_3_5 : decide (((9,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey9_3_5

theorem case3PortValue9_3_6 : case3RowOk ((9,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 9) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue9_3_6

theorem case3PortKey9_3_6 : decide (((9,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey9_3_6

theorem case3PortValues9Part3 : case3R9Part3.all case3RowOk = true := by
  simp only [case3R9Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue9_3_0, case3PortValue9_3_1, case3PortValue9_3_2, case3PortValue9_3_3, case3PortValue9_3_4, case3PortValue9_3_5, case3PortValue9_3_6]
#print axioms case3PortValues9Part3

theorem case3PortKeys9Part3 : case3R9Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R9Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey9_3_0, case3PortKey9_3_1, case3PortKey9_3_2, case3PortKey9_3_3, case3PortKey9_3_4, case3PortKey9_3_5, case3PortKey9_3_6, True.intro⟩
#print axioms case3PortKeys9Part3

theorem case3PortValues9 : case3R9.all case3RowOk = true := by
  simp only [case3R9, List.all_append, Bool.true_and, case3PortValues9Part0, case3PortValues9Part1, case3PortValues9Part2, case3PortValues9Part3]
#print axioms case3PortValues9

theorem case3PortKeys9 : case3R9.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R9, List.all_append, Bool.true_and, case3PortKeys9Part0, case3PortKeys9Part1, case3PortKeys9Part2, case3PortKeys9Part3]
#print axioms case3PortKeys9

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue10_0_0 : case3RowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue10_0_0

theorem case3PortKey10_0_0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey10_0_0

theorem case3PortValue10_0_1 : case3RowOk ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue10_0_1

theorem case3PortKey10_0_1 : decide (((10,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey10_0_1

theorem case3PortValue10_0_2 : case3RowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue10_0_2

theorem case3PortKey10_0_2 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey10_0_2

theorem case3PortValue10_0_3 : case3RowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue10_0_3

theorem case3PortKey10_0_3 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey10_0_3

theorem case3PortValue10_0_4 : case3RowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue10_0_4

theorem case3PortKey10_0_4 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey10_0_4

theorem case3PortValue10_0_5 : case3RowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue10_0_5

theorem case3PortKey10_0_5 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey10_0_5

theorem case3PortValue10_0_6 : case3RowOk ((10,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue10_0_6

theorem case3PortKey10_0_6 : decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey10_0_6

theorem case3PortValue10_0_7 : case3RowOk ((10,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue10_0_7

theorem case3PortKey10_0_7 : decide (((10,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey10_0_7

theorem case3PortValues10Part0 : case3R10Part0.all case3RowOk = true := by
  simp only [case3R10Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue10_0_0, case3PortValue10_0_1, case3PortValue10_0_2, case3PortValue10_0_3, case3PortValue10_0_4, case3PortValue10_0_5, case3PortValue10_0_6, case3PortValue10_0_7]
#print axioms case3PortValues10Part0

theorem case3PortKeys10Part0 : case3R10Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R10Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey10_0_0, case3PortKey10_0_1, case3PortKey10_0_2, case3PortKey10_0_3, case3PortKey10_0_4, case3PortKey10_0_5, case3PortKey10_0_6, case3PortKey10_0_7, True.intro⟩
#print axioms case3PortKeys10Part0

theorem case3PortValue10_1_0 : case3RowOk ((10,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue10_1_0

theorem case3PortKey10_1_0 : decide (((10,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey10_1_0

theorem case3PortValue10_1_1 : case3RowOk ((10,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue10_1_1

theorem case3PortKey10_1_1 : decide (((10,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey10_1_1

theorem case3PortValue10_1_2 : case3RowOk ((10,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue10_1_2

theorem case3PortKey10_1_2 : decide (((10,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey10_1_2

theorem case3PortValue10_1_3 : case3RowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue10_1_3

theorem case3PortKey10_1_3 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey10_1_3

theorem case3PortValue10_1_4 : case3RowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue10_1_4

theorem case3PortKey10_1_4 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey10_1_4

theorem case3PortValue10_1_5 : case3RowOk ((10,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue10_1_5

theorem case3PortKey10_1_5 : decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey10_1_5

theorem case3PortValue10_1_6 : case3RowOk ((10,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue10_1_6

theorem case3PortKey10_1_6 : decide (((10,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey10_1_6

theorem case3PortValue10_1_7 : case3RowOk ((10,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue10_1_7

theorem case3PortKey10_1_7 : decide (((10,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey10_1_7

theorem case3PortValues10Part1 : case3R10Part1.all case3RowOk = true := by
  simp only [case3R10Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue10_1_0, case3PortValue10_1_1, case3PortValue10_1_2, case3PortValue10_1_3, case3PortValue10_1_4, case3PortValue10_1_5, case3PortValue10_1_6, case3PortValue10_1_7]
#print axioms case3PortValues10Part1

theorem case3PortKeys10Part1 : case3R10Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R10Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey10_1_0, case3PortKey10_1_1, case3PortKey10_1_2, case3PortKey10_1_3, case3PortKey10_1_4, case3PortKey10_1_5, case3PortKey10_1_6, case3PortKey10_1_7, True.intro⟩
#print axioms case3PortKeys10Part1

theorem case3PortValue10_2_0 : case3RowOk ((10,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue10_2_0

theorem case3PortKey10_2_0 : decide (((10,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey10_2_0

theorem case3PortValue10_2_1 : case3RowOk ((10,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue10_2_1

theorem case3PortKey10_2_1 : decide (((10,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey10_2_1

theorem case3PortValue10_2_2 : case3RowOk ((10,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue10_2_2

theorem case3PortKey10_2_2 : decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey10_2_2

theorem case3PortValue10_2_3 : case3RowOk ((10,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue10_2_3

theorem case3PortKey10_2_3 : decide (((10,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey10_2_3

theorem case3PortValue10_2_4 : case3RowOk ((10,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue10_2_4

theorem case3PortKey10_2_4 : decide (((10,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey10_2_4

theorem case3PortValue10_2_5 : case3RowOk ((10,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue10_2_5

theorem case3PortKey10_2_5 : decide (((10,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey10_2_5

theorem case3PortValue10_2_6 : case3RowOk ((10,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue10_2_6

theorem case3PortKey10_2_6 : decide (((10,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey10_2_6

theorem case3PortValue10_2_7 : case3RowOk ((10,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue10_2_7

theorem case3PortKey10_2_7 : decide (((10,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey10_2_7

theorem case3PortValues10Part2 : case3R10Part2.all case3RowOk = true := by
  simp only [case3R10Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue10_2_0, case3PortValue10_2_1, case3PortValue10_2_2, case3PortValue10_2_3, case3PortValue10_2_4, case3PortValue10_2_5, case3PortValue10_2_6, case3PortValue10_2_7]
#print axioms case3PortValues10Part2

theorem case3PortKeys10Part2 : case3R10Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R10Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey10_2_0, case3PortKey10_2_1, case3PortKey10_2_2, case3PortKey10_2_3, case3PortKey10_2_4, case3PortKey10_2_5, case3PortKey10_2_6, case3PortKey10_2_7, True.intro⟩
#print axioms case3PortKeys10Part2

theorem case3PortValue10_3_0 : case3RowOk ((10,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue10_3_0

theorem case3PortKey10_3_0 : decide (((10,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey10_3_0

theorem case3PortValue10_3_1 : case3RowOk ((10,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue10_3_1

theorem case3PortKey10_3_1 : decide (((10,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey10_3_1

theorem case3PortValue10_3_2 : case3RowOk ((10,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue10_3_2

theorem case3PortKey10_3_2 : decide (((10,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey10_3_2

theorem case3PortValue10_3_3 : case3RowOk ((10,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue10_3_3

theorem case3PortKey10_3_3 : decide (((10,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey10_3_3

theorem case3PortValue10_3_4 : case3RowOk ((10,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue10_3_4

theorem case3PortKey10_3_4 : decide (((10,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey10_3_4

theorem case3PortValue10_3_5 : case3RowOk ((10,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry111.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup111]
  decide +kernel
#print axioms case3PortValue10_3_5

theorem case3PortKey10_3_5 : decide (((10,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey10_3_5

theorem case3PortValue10_3_6 : case3RowOk ((10,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry113.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup113]
  decide +kernel
#print axioms case3PortValue10_3_6

theorem case3PortKey10_3_6 : decide (((10,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey10_3_6

theorem case3PortValue10_3_7 : case3RowOk ((10,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue10_3_7

theorem case3PortKey10_3_7 : decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey10_3_7

theorem case3PortValues10Part3 : case3R10Part3.all case3RowOk = true := by
  simp only [case3R10Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue10_3_0, case3PortValue10_3_1, case3PortValue10_3_2, case3PortValue10_3_3, case3PortValue10_3_4, case3PortValue10_3_5, case3PortValue10_3_6, case3PortValue10_3_7]
#print axioms case3PortValues10Part3

theorem case3PortKeys10Part3 : case3R10Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R10Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey10_3_0, case3PortKey10_3_1, case3PortKey10_3_2, case3PortKey10_3_3, case3PortKey10_3_4, case3PortKey10_3_5, case3PortKey10_3_6, case3PortKey10_3_7, True.intro⟩
#print axioms case3PortKeys10Part3

theorem case3PortValue10_4_0 : case3RowOk ((10,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue10_4_0

theorem case3PortKey10_4_0 : decide (((10,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey10_4_0

theorem case3PortValue10_4_1 : case3RowOk ((10,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue10_4_1

theorem case3PortKey10_4_1 : decide (((10,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey10_4_1

theorem case3PortValue10_4_2 : case3RowOk ((10,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue10_4_2

theorem case3PortKey10_4_2 : decide (((10,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey10_4_2

theorem case3PortValue10_4_3 : case3RowOk ((10,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue10_4_3

theorem case3PortKey10_4_3 : decide (((10,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey10_4_3

theorem case3PortValue10_4_4 : case3RowOk ((10,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 10) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue10_4_4

theorem case3PortKey10_4_4 : decide (((10,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey10_4_4

theorem case3PortValues10Part4 : case3R10Part4.all case3RowOk = true := by
  simp only [case3R10Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue10_4_0, case3PortValue10_4_1, case3PortValue10_4_2, case3PortValue10_4_3, case3PortValue10_4_4]
#print axioms case3PortValues10Part4

theorem case3PortKeys10Part4 : case3R10Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R10Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey10_4_0, case3PortKey10_4_1, case3PortKey10_4_2, case3PortKey10_4_3, case3PortKey10_4_4, True.intro⟩
#print axioms case3PortKeys10Part4

theorem case3PortValues10 : case3R10.all case3RowOk = true := by
  simp only [case3R10, List.all_append, Bool.true_and, case3PortValues10Part0, case3PortValues10Part1, case3PortValues10Part2, case3PortValues10Part3, case3PortValues10Part4]
#print axioms case3PortValues10

theorem case3PortKeys10 : case3R10.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R10, List.all_append, Bool.true_and, case3PortKeys10Part0, case3PortKeys10Part1, case3PortKeys10Part2, case3PortKeys10Part3, case3PortKeys10Part4]
#print axioms case3PortKeys10

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue11_0_0 : case3RowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue11_0_0

theorem case3PortKey11_0_0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey11_0_0

theorem case3PortValue11_0_1 : case3RowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue11_0_1

theorem case3PortKey11_0_1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey11_0_1

theorem case3PortValue11_0_2 : case3RowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue11_0_2

theorem case3PortKey11_0_2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey11_0_2

theorem case3PortValue11_0_3 : case3RowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue11_0_3

theorem case3PortKey11_0_3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey11_0_3

theorem case3PortValue11_0_4 : case3RowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue11_0_4

theorem case3PortKey11_0_4 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey11_0_4

theorem case3PortValue11_0_5 : case3RowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue11_0_5

theorem case3PortKey11_0_5 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey11_0_5

theorem case3PortValue11_0_6 : case3RowOk ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue11_0_6

theorem case3PortKey11_0_6 : decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey11_0_6

theorem case3PortValue11_0_7 : case3RowOk ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue11_0_7

theorem case3PortKey11_0_7 : decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey11_0_7

theorem case3PortValues11Part0 : case3R11Part0.all case3RowOk = true := by
  simp only [case3R11Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue11_0_0, case3PortValue11_0_1, case3PortValue11_0_2, case3PortValue11_0_3, case3PortValue11_0_4, case3PortValue11_0_5, case3PortValue11_0_6, case3PortValue11_0_7]
#print axioms case3PortValues11Part0

theorem case3PortKeys11Part0 : case3R11Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey11_0_0, case3PortKey11_0_1, case3PortKey11_0_2, case3PortKey11_0_3, case3PortKey11_0_4, case3PortKey11_0_5, case3PortKey11_0_6, case3PortKey11_0_7, True.intro⟩
#print axioms case3PortKeys11Part0

theorem case3PortValue11_1_0 : case3RowOk ((11,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue11_1_0

theorem case3PortKey11_1_0 : decide (((11,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey11_1_0

theorem case3PortValue11_1_1 : case3RowOk ((11,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry106.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup106]
  decide +kernel
#print axioms case3PortValue11_1_1

theorem case3PortKey11_1_1 : decide (((11,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem106)
#print axioms case3PortKey11_1_1

theorem case3PortValue11_1_2 : case3RowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue11_1_2

theorem case3PortKey11_1_2 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey11_1_2

theorem case3PortValue11_1_3 : case3RowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue11_1_3

theorem case3PortKey11_1_3 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey11_1_3

theorem case3PortValue11_1_4 : case3RowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue11_1_4

theorem case3PortKey11_1_4 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey11_1_4

theorem case3PortValue11_1_5 : case3RowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue11_1_5

theorem case3PortKey11_1_5 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey11_1_5

theorem case3PortValue11_1_6 : case3RowOk ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue11_1_6

theorem case3PortKey11_1_6 : decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey11_1_6

theorem case3PortValue11_1_7 : case3RowOk ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue11_1_7

theorem case3PortKey11_1_7 : decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey11_1_7

theorem case3PortValues11Part1 : case3R11Part1.all case3RowOk = true := by
  simp only [case3R11Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue11_1_0, case3PortValue11_1_1, case3PortValue11_1_2, case3PortValue11_1_3, case3PortValue11_1_4, case3PortValue11_1_5, case3PortValue11_1_6, case3PortValue11_1_7]
#print axioms case3PortValues11Part1

theorem case3PortKeys11Part1 : case3R11Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey11_1_0, case3PortKey11_1_1, case3PortKey11_1_2, case3PortKey11_1_3, case3PortKey11_1_4, case3PortKey11_1_5, case3PortKey11_1_6, case3PortKey11_1_7, True.intro⟩
#print axioms case3PortKeys11Part1

theorem case3PortValue11_2_0 : case3RowOk ((11,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue11_2_0

theorem case3PortKey11_2_0 : decide (((11,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey11_2_0

theorem case3PortValue11_2_1 : case3RowOk ((11,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry107.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup107]
  decide +kernel
#print axioms case3PortValue11_2_1

theorem case3PortKey11_2_1 : decide (((11,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem107)
#print axioms case3PortKey11_2_1

theorem case3PortValue11_2_2 : case3RowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue11_2_2

theorem case3PortKey11_2_2 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey11_2_2

theorem case3PortValue11_2_3 : case3RowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue11_2_3

theorem case3PortKey11_2_3 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey11_2_3

theorem case3PortValue11_2_4 : case3RowOk ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue11_2_4

theorem case3PortKey11_2_4 : decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey11_2_4

theorem case3PortValue11_2_5 : case3RowOk ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue11_2_5

theorem case3PortKey11_2_5 : decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey11_2_5

theorem case3PortValue11_2_6 : case3RowOk ((11,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue11_2_6

theorem case3PortKey11_2_6 : decide (((11,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey11_2_6

theorem case3PortValue11_2_7 : case3RowOk ((11,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry108.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup108]
  decide +kernel
#print axioms case3PortValue11_2_7

theorem case3PortKey11_2_7 : decide (((11,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem108)
#print axioms case3PortKey11_2_7

theorem case3PortValues11Part2 : case3R11Part2.all case3RowOk = true := by
  simp only [case3R11Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue11_2_0, case3PortValue11_2_1, case3PortValue11_2_2, case3PortValue11_2_3, case3PortValue11_2_4, case3PortValue11_2_5, case3PortValue11_2_6, case3PortValue11_2_7]
#print axioms case3PortValues11Part2

theorem case3PortKeys11Part2 : case3R11Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey11_2_0, case3PortKey11_2_1, case3PortKey11_2_2, case3PortKey11_2_3, case3PortKey11_2_4, case3PortKey11_2_5, case3PortKey11_2_6, case3PortKey11_2_7, True.intro⟩
#print axioms case3PortKeys11Part2

theorem case3PortValue11_3_0 : case3RowOk ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue11_3_0

theorem case3PortKey11_3_0 : decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey11_3_0

theorem case3PortValue11_3_1 : case3RowOk ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue11_3_1

theorem case3PortKey11_3_1 : decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey11_3_1

theorem case3PortValue11_3_2 : case3RowOk ((11,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue11_3_2

theorem case3PortKey11_3_2 : decide (((11,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey11_3_2

theorem case3PortValue11_3_3 : case3RowOk ((11,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry109.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup109]
  decide +kernel
#print axioms case3PortValue11_3_3

theorem case3PortKey11_3_3 : decide (((11,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem109)
#print axioms case3PortKey11_3_3

theorem case3PortValue11_3_4 : case3RowOk ((11,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue11_3_4

theorem case3PortKey11_3_4 : decide (((11,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey11_3_4

theorem case3PortValue11_3_5 : case3RowOk ((11,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry110.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup110]
  decide +kernel
#print axioms case3PortValue11_3_5

theorem case3PortKey11_3_5 : decide (((11,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem110)
#print axioms case3PortKey11_3_5

theorem case3PortValue11_3_6 : case3RowOk ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue11_3_6

theorem case3PortKey11_3_6 : decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey11_3_6

theorem case3PortValue11_3_7 : case3RowOk ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue11_3_7

theorem case3PortKey11_3_7 : decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey11_3_7

theorem case3PortValues11Part3 : case3R11Part3.all case3RowOk = true := by
  simp only [case3R11Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue11_3_0, case3PortValue11_3_1, case3PortValue11_3_2, case3PortValue11_3_3, case3PortValue11_3_4, case3PortValue11_3_5, case3PortValue11_3_6, case3PortValue11_3_7]
#print axioms case3PortValues11Part3

theorem case3PortKeys11Part3 : case3R11Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey11_3_0, case3PortKey11_3_1, case3PortKey11_3_2, case3PortKey11_3_3, case3PortKey11_3_4, case3PortKey11_3_5, case3PortKey11_3_6, case3PortKey11_3_7, True.intro⟩
#print axioms case3PortKeys11Part3

theorem case3PortValue11_4_0 : case3RowOk ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry111.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup111]
  decide +kernel
#print axioms case3PortValue11_4_0

theorem case3PortKey11_4_0 : decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey11_4_0

theorem case3PortValue11_4_1 : case3RowOk ((11,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry112.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup112]
  decide +kernel
#print axioms case3PortValue11_4_1

theorem case3PortKey11_4_1 : decide (((11,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey11_4_1

theorem case3PortValue11_4_2 : case3RowOk ((11,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry125.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup125]
  decide +kernel
#print axioms case3PortValue11_4_2

theorem case3PortKey11_4_2 : decide (((11,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem125)
#print axioms case3PortKey11_4_2

theorem case3PortValue11_4_3 : case3RowOk ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry113.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup113]
  decide +kernel
#print axioms case3PortValue11_4_3

theorem case3PortKey11_4_3 : decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey11_4_3

theorem case3PortValue11_4_4 : case3RowOk ((11,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry114.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup114]
  decide +kernel
#print axioms case3PortValue11_4_4

theorem case3PortKey11_4_4 : decide (((11,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey11_4_4

theorem case3PortValue11_4_5 : case3RowOk ((11,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry127.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup127]
  decide +kernel
#print axioms case3PortValue11_4_5

theorem case3PortKey11_4_5 : decide (((11,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem127)
#print axioms case3PortKey11_4_5

theorem case3PortValue11_4_6 : case3RowOk ((11,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry129.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup129]
  decide +kernel
#print axioms case3PortValue11_4_6

theorem case3PortKey11_4_6 : decide (((11,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem129)
#print axioms case3PortKey11_4_6

theorem case3PortValue11_4_7 : case3RowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue11_4_7

theorem case3PortKey11_4_7 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey11_4_7

theorem case3PortValues11Part4 : case3R11Part4.all case3RowOk = true := by
  simp only [case3R11Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue11_4_0, case3PortValue11_4_1, case3PortValue11_4_2, case3PortValue11_4_3, case3PortValue11_4_4, case3PortValue11_4_5, case3PortValue11_4_6, case3PortValue11_4_7]
#print axioms case3PortValues11Part4

theorem case3PortKeys11Part4 : case3R11Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey11_4_0, case3PortKey11_4_1, case3PortKey11_4_2, case3PortKey11_4_3, case3PortKey11_4_4, case3PortKey11_4_5, case3PortKey11_4_6, case3PortKey11_4_7, True.intro⟩
#print axioms case3PortKeys11Part4

theorem case3PortValue11_5_0 : case3RowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue11_5_0

theorem case3PortKey11_5_0 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey11_5_0

theorem case3PortValue11_5_1 : case3RowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue11_5_1

theorem case3PortKey11_5_1 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey11_5_1

theorem case3PortValue11_5_2 : case3RowOk ((11,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue11_5_2

theorem case3PortKey11_5_2 : decide (((11,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey11_5_2

theorem case3PortValue11_5_3 : case3RowOk ((11,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry102.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup102]
  decide +kernel
#print axioms case3PortValue11_5_3

theorem case3PortKey11_5_3 : decide (((11,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey11_5_3

theorem case3PortValue11_5_4 : case3RowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue11_5_4

theorem case3PortKey11_5_4 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey11_5_4

theorem case3PortValue11_5_5 : case3RowOk ((11,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue11_5_5

theorem case3PortKey11_5_5 : decide (((11,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey11_5_5

theorem case3PortValue11_5_6 : case3RowOk ((11,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry103.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup103]
  decide +kernel
#print axioms case3PortValue11_5_6

theorem case3PortKey11_5_6 : decide (((11,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey11_5_6

theorem case3PortValue11_5_7 : case3RowOk ((11,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry104.1)
    (case3LookupBlock case3BlockCache 11) = 0) = true
  rw [case3PortBLookup104]
  decide +kernel
#print axioms case3PortValue11_5_7

theorem case3PortKey11_5_7 : decide (((11,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey11_5_7

theorem case3PortValues11Part5 : case3R11Part5.all case3RowOk = true := by
  simp only [case3R11Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue11_5_0, case3PortValue11_5_1, case3PortValue11_5_2, case3PortValue11_5_3, case3PortValue11_5_4, case3PortValue11_5_5, case3PortValue11_5_6, case3PortValue11_5_7]
#print axioms case3PortValues11Part5

theorem case3PortKeys11Part5 : case3R11Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey11_5_0, case3PortKey11_5_1, case3PortKey11_5_2, case3PortKey11_5_3, case3PortKey11_5_4, case3PortKey11_5_5, case3PortKey11_5_6, case3PortKey11_5_7, True.intro⟩
#print axioms case3PortKeys11Part5

theorem case3PortValues11 : case3R11.all case3RowOk = true := by
  simp only [case3R11, List.all_append, Bool.true_and, case3PortValues11Part0, case3PortValues11Part1, case3PortValues11Part2, case3PortValues11Part3, case3PortValues11Part4, case3PortValues11Part5]
#print axioms case3PortValues11

theorem case3PortKeys11 : case3R11.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R11, List.all_append, Bool.true_and, case3PortKeys11Part0, case3PortKeys11Part1, case3PortKeys11Part2, case3PortKeys11Part3, case3PortKeys11Part4, case3PortKeys11Part5]
#print axioms case3PortKeys11

end Conjectures.Erdos.P931.FourThree
