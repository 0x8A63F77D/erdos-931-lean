module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue13_0_0 : case3RowOk ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue13_0_0

theorem case3PortKey13_0_0 : decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey13_0_0

theorem case3PortValue13_0_1 : case3RowOk ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue13_0_1

theorem case3PortKey13_0_1 : decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey13_0_1

theorem case3PortValue13_0_2 : case3RowOk ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue13_0_2

theorem case3PortKey13_0_2 : decide (((13,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey13_0_2

theorem case3PortValue13_0_3 : case3RowOk ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue13_0_3

theorem case3PortKey13_0_3 : decide (((13,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey13_0_3

theorem case3PortValue13_0_4 : case3RowOk ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue13_0_4

theorem case3PortKey13_0_4 : decide (((13,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey13_0_4

theorem case3PortValue13_0_5 : case3RowOk ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue13_0_5

theorem case3PortKey13_0_5 : decide (((13,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey13_0_5

theorem case3PortValue13_0_6 : case3RowOk ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry6.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup6]
  decide +kernel
#print axioms case3PortValue13_0_6

theorem case3PortKey13_0_6 : decide (((13,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey13_0_6

theorem case3PortValue13_0_7 : case3RowOk ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue13_0_7

theorem case3PortKey13_0_7 : decide (((13,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey13_0_7

theorem case3PortValues13Part0 : case3R13Part0.all case3RowOk = true := by
  simp only [case3R13Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_0_0, case3PortValue13_0_1, case3PortValue13_0_2, case3PortValue13_0_3, case3PortValue13_0_4, case3PortValue13_0_5, case3PortValue13_0_6, case3PortValue13_0_7]
#print axioms case3PortValues13Part0

theorem case3PortKeys13Part0 : case3R13Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_0_0, case3PortKey13_0_1, case3PortKey13_0_2, case3PortKey13_0_3, case3PortKey13_0_4, case3PortKey13_0_5, case3PortKey13_0_6, case3PortKey13_0_7, True.intro⟩
#print axioms case3PortKeys13Part0

theorem case3PortValue13_1_0 : case3RowOk ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue13_1_0

theorem case3PortKey13_1_0 : decide (((13,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey13_1_0

theorem case3PortValue13_1_1 : case3RowOk ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue13_1_1

theorem case3PortKey13_1_1 : decide (((13,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey13_1_1

theorem case3PortValue13_1_2 : case3RowOk ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue13_1_2

theorem case3PortKey13_1_2 : decide (((13,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey13_1_2

theorem case3PortValue13_1_3 : case3RowOk ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry15.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup15]
  decide +kernel
#print axioms case3PortValue13_1_3

theorem case3PortKey13_1_3 : decide (((13,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey13_1_3

theorem case3PortValue13_1_4 : case3RowOk ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue13_1_4

theorem case3PortKey13_1_4 : decide (((13,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey13_1_4

theorem case3PortValue13_1_5 : case3RowOk ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue13_1_5

theorem case3PortKey13_1_5 : decide (((13,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey13_1_5

theorem case3PortValue13_1_6 : case3RowOk ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry22.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup22]
  decide +kernel
#print axioms case3PortValue13_1_6

theorem case3PortKey13_1_6 : decide (((13,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey13_1_6

theorem case3PortValue13_1_7 : case3RowOk ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry27.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup27]
  decide +kernel
#print axioms case3PortValue13_1_7

theorem case3PortKey13_1_7 : decide (((13,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey13_1_7

theorem case3PortValues13Part1 : case3R13Part1.all case3RowOk = true := by
  simp only [case3R13Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_1_0, case3PortValue13_1_1, case3PortValue13_1_2, case3PortValue13_1_3, case3PortValue13_1_4, case3PortValue13_1_5, case3PortValue13_1_6, case3PortValue13_1_7]
#print axioms case3PortValues13Part1

theorem case3PortKeys13Part1 : case3R13Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_1_0, case3PortKey13_1_1, case3PortKey13_1_2, case3PortKey13_1_3, case3PortKey13_1_4, case3PortKey13_1_5, case3PortKey13_1_6, case3PortKey13_1_7, True.intro⟩
#print axioms case3PortKeys13Part1

theorem case3PortValue13_2_0 : case3RowOk ((13,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry49.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup49]
  decide +kernel
#print axioms case3PortValue13_2_0

theorem case3PortKey13_2_0 : decide (((13,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey13_2_0

theorem case3PortValue13_2_1 : case3RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue13_2_1

theorem case3PortKey13_2_1 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey13_2_1

theorem case3PortValue13_2_2 : case3RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue13_2_2

theorem case3PortKey13_2_2 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey13_2_2

theorem case3PortValue13_2_3 : case3RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue13_2_3

theorem case3PortKey13_2_3 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey13_2_3

theorem case3PortValue13_2_4 : case3RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue13_2_4

theorem case3PortKey13_2_4 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey13_2_4

theorem case3PortValue13_2_5 : case3RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue13_2_5

theorem case3PortKey13_2_5 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey13_2_5

theorem case3PortValue13_2_6 : case3RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue13_2_6

theorem case3PortKey13_2_6 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey13_2_6

theorem case3PortValue13_2_7 : case3RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue13_2_7

theorem case3PortKey13_2_7 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey13_2_7

theorem case3PortValues13Part2 : case3R13Part2.all case3RowOk = true := by
  simp only [case3R13Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_2_0, case3PortValue13_2_1, case3PortValue13_2_2, case3PortValue13_2_3, case3PortValue13_2_4, case3PortValue13_2_5, case3PortValue13_2_6, case3PortValue13_2_7]
#print axioms case3PortValues13Part2

theorem case3PortKeys13Part2 : case3R13Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_2_0, case3PortKey13_2_1, case3PortKey13_2_2, case3PortKey13_2_3, case3PortKey13_2_4, case3PortKey13_2_5, case3PortKey13_2_6, case3PortKey13_2_7, True.intro⟩
#print axioms case3PortKeys13Part2

theorem case3PortValue13_3_0 : case3RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue13_3_0

theorem case3PortKey13_3_0 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey13_3_0

theorem case3PortValue13_3_1 : case3RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 13) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue13_3_1

theorem case3PortKey13_3_1 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey13_3_1

theorem case3PortValues13Part3 : case3R13Part3.all case3RowOk = true := by
  simp only [case3R13Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_3_0, case3PortValue13_3_1]
#print axioms case3PortValues13Part3

theorem case3PortKeys13Part3 : case3R13Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_3_0, case3PortKey13_3_1, True.intro⟩
#print axioms case3PortKeys13Part3

theorem case3PortValues13 : case3R13.all case3RowOk = true := by
  simp only [case3R13, List.all_append, Bool.true_and, case3PortValues13Part0, case3PortValues13Part1, case3PortValues13Part2, case3PortValues13Part3]
#print axioms case3PortValues13

theorem case3PortKeys13 : case3R13.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13, List.all_append, Bool.true_and, case3PortKeys13Part0, case3PortKeys13Part1, case3PortKeys13Part2, case3PortKeys13Part3]
#print axioms case3PortKeys13

end Conjectures.Erdos.P931.FourThree
