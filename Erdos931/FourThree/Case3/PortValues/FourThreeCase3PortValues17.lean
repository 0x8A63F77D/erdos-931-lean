module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue17_0_0 : case3RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue17_0_0

theorem case3PortKey17_0_0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey17_0_0

theorem case3PortValue17_0_1 : case3RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue17_0_1

theorem case3PortKey17_0_1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey17_0_1

theorem case3PortValue17_0_2 : case3RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue17_0_2

theorem case3PortKey17_0_2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey17_0_2

theorem case3PortValue17_0_3 : case3RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue17_0_3

theorem case3PortKey17_0_3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey17_0_3

theorem case3PortValue17_0_4 : case3RowOk ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue17_0_4

theorem case3PortKey17_0_4 : decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey17_0_4

theorem case3PortValue17_0_5 : case3RowOk ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue17_0_5

theorem case3PortKey17_0_5 : decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey17_0_5

theorem case3PortValue17_0_6 : case3RowOk ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue17_0_6

theorem case3PortKey17_0_6 : decide (((17,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey17_0_6

theorem case3PortValue17_0_7 : case3RowOk ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue17_0_7

theorem case3PortKey17_0_7 : decide (((17,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey17_0_7

theorem case3PortValues17Part0 : case3R17Part0.all case3RowOk = true := by
  simp only [case3R17Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_0_0, case3PortValue17_0_1, case3PortValue17_0_2, case3PortValue17_0_3, case3PortValue17_0_4, case3PortValue17_0_5, case3PortValue17_0_6, case3PortValue17_0_7]
#print axioms case3PortValues17Part0

theorem case3PortKeys17Part0 : case3R17Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_0_0, case3PortKey17_0_1, case3PortKey17_0_2, case3PortKey17_0_3, case3PortKey17_0_4, case3PortKey17_0_5, case3PortKey17_0_6, case3PortKey17_0_7, True.intro⟩
#print axioms case3PortKeys17Part0

theorem case3PortValue17_1_0 : case3RowOk ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue17_1_0

theorem case3PortKey17_1_0 : decide (((17,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey17_1_0

theorem case3PortValue17_1_1 : case3RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue17_1_1

theorem case3PortKey17_1_1 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey17_1_1

theorem case3PortValue17_1_2 : case3RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue17_1_2

theorem case3PortKey17_1_2 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey17_1_2

theorem case3PortValue17_1_3 : case3RowOk ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue17_1_3

theorem case3PortKey17_1_3 : decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey17_1_3

theorem case3PortValue17_1_4 : case3RowOk ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue17_1_4

theorem case3PortKey17_1_4 : decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey17_1_4

theorem case3PortValue17_1_5 : case3RowOk ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue17_1_5

theorem case3PortKey17_1_5 : decide (((17,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey17_1_5

theorem case3PortValue17_1_6 : case3RowOk ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue17_1_6

theorem case3PortKey17_1_6 : decide (((17,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey17_1_6

theorem case3PortValue17_1_7 : case3RowOk ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue17_1_7

theorem case3PortKey17_1_7 : decide (((17,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey17_1_7

theorem case3PortValues17Part1 : case3R17Part1.all case3RowOk = true := by
  simp only [case3R17Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_1_0, case3PortValue17_1_1, case3PortValue17_1_2, case3PortValue17_1_3, case3PortValue17_1_4, case3PortValue17_1_5, case3PortValue17_1_6, case3PortValue17_1_7]
#print axioms case3PortValues17Part1

theorem case3PortKeys17Part1 : case3R17Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_1_0, case3PortKey17_1_1, case3PortKey17_1_2, case3PortKey17_1_3, case3PortKey17_1_4, case3PortKey17_1_5, case3PortKey17_1_6, case3PortKey17_1_7, True.intro⟩
#print axioms case3PortKeys17Part1

theorem case3PortValue17_2_0 : case3RowOk ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue17_2_0

theorem case3PortKey17_2_0 : decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey17_2_0

theorem case3PortValue17_2_1 : case3RowOk ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue17_2_1

theorem case3PortKey17_2_1 : decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey17_2_1

theorem case3PortValue17_2_2 : case3RowOk ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue17_2_2

theorem case3PortKey17_2_2 : decide (((17,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey17_2_2

theorem case3PortValue17_2_3 : case3RowOk ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue17_2_3

theorem case3PortKey17_2_3 : decide (((17,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey17_2_3

theorem case3PortValue17_2_4 : case3RowOk ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue17_2_4

theorem case3PortKey17_2_4 : decide (((17,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey17_2_4

theorem case3PortValue17_2_5 : case3RowOk ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue17_2_5

theorem case3PortKey17_2_5 : decide (((17,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey17_2_5

theorem case3PortValue17_2_6 : case3RowOk ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue17_2_6

theorem case3PortKey17_2_6 : decide (((17,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey17_2_6

theorem case3PortValue17_2_7 : case3RowOk ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue17_2_7

theorem case3PortKey17_2_7 : decide (((17,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey17_2_7

theorem case3PortValues17Part2 : case3R17Part2.all case3RowOk = true := by
  simp only [case3R17Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_2_0, case3PortValue17_2_1, case3PortValue17_2_2, case3PortValue17_2_3, case3PortValue17_2_4, case3PortValue17_2_5, case3PortValue17_2_6, case3PortValue17_2_7]
#print axioms case3PortValues17Part2

theorem case3PortKeys17Part2 : case3R17Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_2_0, case3PortKey17_2_1, case3PortKey17_2_2, case3PortKey17_2_3, case3PortKey17_2_4, case3PortKey17_2_5, case3PortKey17_2_6, case3PortKey17_2_7, True.intro⟩
#print axioms case3PortKeys17Part2

theorem case3PortValue17_3_0 : case3RowOk ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue17_3_0

theorem case3PortKey17_3_0 : decide (((17,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey17_3_0

theorem case3PortValue17_3_1 : case3RowOk ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue17_3_1

theorem case3PortKey17_3_1 : decide (((17,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey17_3_1

theorem case3PortValue17_3_2 : case3RowOk ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue17_3_2

theorem case3PortKey17_3_2 : decide (((17,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey17_3_2

theorem case3PortValue17_3_3 : case3RowOk ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry111.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup111]
  decide +kernel
#print axioms case3PortValue17_3_3

theorem case3PortKey17_3_3 : decide (((17,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey17_3_3

theorem case3PortValue17_3_4 : case3RowOk ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry112.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup112]
  decide +kernel
#print axioms case3PortValue17_3_4

theorem case3PortKey17_3_4 : decide (((17,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey17_3_4

theorem case3PortValue17_3_5 : case3RowOk ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry113.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup113]
  decide +kernel
#print axioms case3PortValue17_3_5

theorem case3PortKey17_3_5 : decide (((17,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey17_3_5

theorem case3PortValue17_3_6 : case3RowOk ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry114.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup114]
  decide +kernel
#print axioms case3PortValue17_3_6

theorem case3PortKey17_3_6 : decide (((17,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey17_3_6

theorem case3PortValue17_3_7 : case3RowOk ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue17_3_7

theorem case3PortKey17_3_7 : decide (((17,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey17_3_7

theorem case3PortValues17Part3 : case3R17Part3.all case3RowOk = true := by
  simp only [case3R17Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_3_0, case3PortValue17_3_1, case3PortValue17_3_2, case3PortValue17_3_3, case3PortValue17_3_4, case3PortValue17_3_5, case3PortValue17_3_6, case3PortValue17_3_7]
#print axioms case3PortValues17Part3

theorem case3PortKeys17Part3 : case3R17Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_3_0, case3PortKey17_3_1, case3PortKey17_3_2, case3PortKey17_3_3, case3PortKey17_3_4, case3PortKey17_3_5, case3PortKey17_3_6, case3PortKey17_3_7, True.intro⟩
#print axioms case3PortKeys17Part3

theorem case3PortValue17_4_0 : case3RowOk ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue17_4_0

theorem case3PortKey17_4_0 : decide (((17,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey17_4_0

theorem case3PortValue17_4_1 : case3RowOk ((17,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue17_4_1

theorem case3PortKey17_4_1 : decide (((17,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey17_4_1

theorem case3PortValue17_4_2 : case3RowOk ((17,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 17) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue17_4_2

theorem case3PortKey17_4_2 : decide (((17,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey17_4_2

theorem case3PortValues17Part4 : case3R17Part4.all case3RowOk = true := by
  simp only [case3R17Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_4_0, case3PortValue17_4_1, case3PortValue17_4_2]
#print axioms case3PortValues17Part4

theorem case3PortKeys17Part4 : case3R17Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_4_0, case3PortKey17_4_1, case3PortKey17_4_2, True.intro⟩
#print axioms case3PortKeys17Part4

theorem case3PortValues17 : case3R17.all case3RowOk = true := by
  simp only [case3R17, List.all_append, Bool.true_and, case3PortValues17Part0, case3PortValues17Part1, case3PortValues17Part2, case3PortValues17Part3, case3PortValues17Part4]
#print axioms case3PortValues17

theorem case3PortKeys17 : case3R17.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17, List.all_append, Bool.true_and, case3PortKeys17Part0, case3PortKeys17Part1, case3PortKeys17Part2, case3PortKeys17Part3, case3PortKeys17Part4]
#print axioms case3PortKeys17

end Conjectures.Erdos.P931.FourThree
