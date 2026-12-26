module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue13_0_0 : case2RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue13_0_0

theorem case2PortKey13_0_0 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey13_0_0

theorem case2PortValue13_0_1 : case2RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue13_0_1

theorem case2PortKey13_0_1 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey13_0_1

theorem case2PortValue13_0_2 : case2RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue13_0_2

theorem case2PortKey13_0_2 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey13_0_2

theorem case2PortValue13_0_3 : case2RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue13_0_3

theorem case2PortKey13_0_3 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey13_0_3

theorem case2PortValue13_0_4 : case2RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry58.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup58]
  decide +kernel
#print axioms case2PortValue13_0_4

theorem case2PortKey13_0_4 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey13_0_4

theorem case2PortValue13_0_5 : case2RowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry62.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup62]
  decide +kernel
#print axioms case2PortValue13_0_5

theorem case2PortKey13_0_5 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey13_0_5

theorem case2PortValue13_0_6 : case2RowOk ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry67.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup67]
  decide +kernel
#print axioms case2PortValue13_0_6

theorem case2PortKey13_0_6 : decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey13_0_6

theorem case2PortValue13_0_7 : case2RowOk ((13,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry75.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup75]
  decide +kernel
#print axioms case2PortValue13_0_7

theorem case2PortKey13_0_7 : decide (((13,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem75)
#print axioms case2PortKey13_0_7

theorem case2PortValues13Part0 : case2R13Part0.all case2RowOk = true := by
  simp only [case2R13Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_0_0, case2PortValue13_0_1, case2PortValue13_0_2, case2PortValue13_0_3, case2PortValue13_0_4, case2PortValue13_0_5, case2PortValue13_0_6, case2PortValue13_0_7]
#print axioms case2PortValues13Part0

theorem case2PortKeys13Part0 : case2R13Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_0_0, case2PortKey13_0_1, case2PortKey13_0_2, case2PortKey13_0_3, case2PortKey13_0_4, case2PortKey13_0_5, case2PortKey13_0_6, case2PortKey13_0_7, True.intro⟩
#print axioms case2PortKeys13Part0

theorem case2PortValue13_1_0 : case2RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue13_1_0

theorem case2PortKey13_1_0 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey13_1_0

theorem case2PortValue13_1_1 : case2RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue13_1_1

theorem case2PortKey13_1_1 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey13_1_1

theorem case2PortValue13_1_2 : case2RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry59.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup59]
  decide +kernel
#print axioms case2PortValue13_1_2

theorem case2PortKey13_1_2 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey13_1_2

theorem case2PortValue13_1_3 : case2RowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry63.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup63]
  decide +kernel
#print axioms case2PortValue13_1_3

theorem case2PortKey13_1_3 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey13_1_3

theorem case2PortValue13_1_4 : case2RowOk ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry68.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup68]
  decide +kernel
#print axioms case2PortValue13_1_4

theorem case2PortKey13_1_4 : decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey13_1_4

theorem case2PortValue13_1_5 : case2RowOk ((13,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry76.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup76]
  decide +kernel
#print axioms case2PortValue13_1_5

theorem case2PortKey13_1_5 : decide (((13,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem76)
#print axioms case2PortKey13_1_5

theorem case2PortValue13_1_6 : case2RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry60.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup60]
  decide +kernel
#print axioms case2PortValue13_1_6

theorem case2PortKey13_1_6 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey13_1_6

theorem case2PortValue13_1_7 : case2RowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry64.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup64]
  decide +kernel
#print axioms case2PortValue13_1_7

theorem case2PortKey13_1_7 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey13_1_7

theorem case2PortValues13Part1 : case2R13Part1.all case2RowOk = true := by
  simp only [case2R13Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_1_0, case2PortValue13_1_1, case2PortValue13_1_2, case2PortValue13_1_3, case2PortValue13_1_4, case2PortValue13_1_5, case2PortValue13_1_6, case2PortValue13_1_7]
#print axioms case2PortValues13Part1

theorem case2PortKeys13Part1 : case2R13Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_1_0, case2PortKey13_1_1, case2PortKey13_1_2, case2PortKey13_1_3, case2PortKey13_1_4, case2PortKey13_1_5, case2PortKey13_1_6, case2PortKey13_1_7, True.intro⟩
#print axioms case2PortKeys13Part1

theorem case2PortValue13_2_0 : case2RowOk ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry69.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup69]
  decide +kernel
#print axioms case2PortValue13_2_0

theorem case2PortKey13_2_0 : decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey13_2_0

theorem case2PortValue13_2_1 : case2RowOk ((13,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry77.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup77]
  decide +kernel
#print axioms case2PortValue13_2_1

theorem case2PortKey13_2_1 : decide (((13,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem77)
#print axioms case2PortKey13_2_1

theorem case2PortValue13_2_2 : case2RowOk ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry70.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup70]
  decide +kernel
#print axioms case2PortValue13_2_2

theorem case2PortKey13_2_2 : decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey13_2_2

theorem case2PortValue13_2_3 : case2RowOk ((13,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry78.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup78]
  decide +kernel
#print axioms case2PortValue13_2_3

theorem case2PortKey13_2_3 : decide (((13,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem78)
#print axioms case2PortKey13_2_3

theorem case2PortValue13_2_4 : case2RowOk ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry71.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup71]
  decide +kernel
#print axioms case2PortValue13_2_4

theorem case2PortKey13_2_4 : decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey13_2_4

theorem case2PortValue13_2_5 : case2RowOk ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry79.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup79]
  decide +kernel
#print axioms case2PortValue13_2_5

theorem case2PortKey13_2_5 : decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey13_2_5

theorem case2PortValue13_2_6 : case2RowOk ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry80.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup80]
  decide +kernel
#print axioms case2PortValue13_2_6

theorem case2PortKey13_2_6 : decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem80)
#print axioms case2PortKey13_2_6

theorem case2PortValue13_2_7 : case2RowOk ((13,⟨1,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry91.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup91]
  decide +kernel
#print axioms case2PortValue13_2_7

theorem case2PortKey13_2_7 : decide (((13,⟨1,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem91)
#print axioms case2PortKey13_2_7

theorem case2PortValues13Part2 : case2R13Part2.all case2RowOk = true := by
  simp only [case2R13Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_2_0, case2PortValue13_2_1, case2PortValue13_2_2, case2PortValue13_2_3, case2PortValue13_2_4, case2PortValue13_2_5, case2PortValue13_2_6, case2PortValue13_2_7]
#print axioms case2PortValues13Part2

theorem case2PortKeys13Part2 : case2R13Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_2_0, case2PortKey13_2_1, case2PortKey13_2_2, case2PortKey13_2_3, case2PortKey13_2_4, case2PortKey13_2_5, case2PortKey13_2_6, case2PortKey13_2_7, True.intro⟩
#print axioms case2PortKeys13Part2

theorem case2PortValue13_3_0 : case2RowOk ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry81.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup81]
  decide +kernel
#print axioms case2PortValue13_3_0

theorem case2PortKey13_3_0 : decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem81)
#print axioms case2PortKey13_3_0

theorem case2PortValue13_3_1 : case2RowOk ((13,⟨1,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry93.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup93]
  decide +kernel
#print axioms case2PortValue13_3_1

theorem case2PortKey13_3_1 : decide (((13,⟨1,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem93)
#print axioms case2PortKey13_3_1

theorem case2PortValue13_3_2 : case2RowOk ((13,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry57.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup57]
  decide +kernel
#print axioms case2PortValue13_3_2

theorem case2PortKey13_3_2 : decide (((13,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey13_3_2

theorem case2PortValue13_3_3 : case2RowOk ((13,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry61.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup61]
  decide +kernel
#print axioms case2PortValue13_3_3

theorem case2PortKey13_3_3 : decide (((13,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey13_3_3

theorem case2PortValue13_3_4 : case2RowOk ((13,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry65.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup65]
  decide +kernel
#print axioms case2PortValue13_3_4

theorem case2PortKey13_3_4 : decide (((13,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey13_3_4

theorem case2PortValue13_3_5 : case2RowOk ((13,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry72.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup72]
  decide +kernel
#print axioms case2PortValue13_3_5

theorem case2PortKey13_3_5 : decide (((13,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem72)
#print axioms case2PortKey13_3_5

theorem case2PortValue13_3_6 : case2RowOk ((13,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry66.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup66]
  decide +kernel
#print axioms case2PortValue13_3_6

theorem case2PortKey13_3_6 : decide (((13,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey13_3_6

theorem case2PortValue13_3_7 : case2RowOk ((13,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry73.1)
    (case2LookupBlock case2BlockCache 13) = 0) = true
  rw [case2PortBLookup73]
  decide +kernel
#print axioms case2PortValue13_3_7

theorem case2PortKey13_3_7 : decide (((13,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem73)
#print axioms case2PortKey13_3_7

theorem case2PortValues13Part3 : case2R13Part3.all case2RowOk = true := by
  simp only [case2R13Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_3_0, case2PortValue13_3_1, case2PortValue13_3_2, case2PortValue13_3_3, case2PortValue13_3_4, case2PortValue13_3_5, case2PortValue13_3_6, case2PortValue13_3_7]
#print axioms case2PortValues13Part3

theorem case2PortKeys13Part3 : case2R13Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_3_0, case2PortKey13_3_1, case2PortKey13_3_2, case2PortKey13_3_3, case2PortKey13_3_4, case2PortKey13_3_5, case2PortKey13_3_6, case2PortKey13_3_7, True.intro⟩
#print axioms case2PortKeys13Part3

theorem case2PortValues13 : case2R13.all case2RowOk = true := by
  simp only [case2R13, List.all_append, Bool.true_and, case2PortValues13Part0, case2PortValues13Part1, case2PortValues13Part2, case2PortValues13Part3]
#print axioms case2PortValues13

theorem case2PortKeys13 : case2R13.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13, List.all_append, Bool.true_and, case2PortKeys13Part0, case2PortKeys13Part1, case2PortKeys13Part2, case2PortKeys13Part3]
#print axioms case2PortKeys13

end Conjectures.Erdos.P931.FourThree
