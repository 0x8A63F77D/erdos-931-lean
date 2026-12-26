module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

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
