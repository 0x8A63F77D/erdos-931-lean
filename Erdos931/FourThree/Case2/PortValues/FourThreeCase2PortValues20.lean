module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue20_0_0 : case2RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue20_0_0

theorem case2PortKey20_0_0 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey20_0_0

theorem case2PortValue20_0_1 : case2RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue20_0_1

theorem case2PortKey20_0_1 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey20_0_1

theorem case2PortValue20_0_2 : case2RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue20_0_2

theorem case2PortKey20_0_2 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey20_0_2

theorem case2PortValue20_0_3 : case2RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue20_0_3

theorem case2PortKey20_0_3 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey20_0_3

theorem case2PortValue20_0_4 : case2RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry58.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup58]
  decide +kernel
#print axioms case2PortValue20_0_4

theorem case2PortKey20_0_4 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey20_0_4

theorem case2PortValue20_0_5 : case2RowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry62.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup62]
  decide +kernel
#print axioms case2PortValue20_0_5

theorem case2PortKey20_0_5 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey20_0_5

theorem case2PortValue20_0_6 : case2RowOk ((20,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry67.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup67]
  decide +kernel
#print axioms case2PortValue20_0_6

theorem case2PortKey20_0_6 : decide (((20,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey20_0_6

theorem case2PortValue20_0_7 : case2RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue20_0_7

theorem case2PortKey20_0_7 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey20_0_7

theorem case2PortValues20Part0 : case2R20Part0.all case2RowOk = true := by
  simp only [case2R20Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue20_0_0, case2PortValue20_0_1, case2PortValue20_0_2, case2PortValue20_0_3, case2PortValue20_0_4, case2PortValue20_0_5, case2PortValue20_0_6, case2PortValue20_0_7]
#print axioms case2PortValues20Part0

theorem case2PortKeys20Part0 : case2R20Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey20_0_0, case2PortKey20_0_1, case2PortKey20_0_2, case2PortKey20_0_3, case2PortKey20_0_4, case2PortKey20_0_5, case2PortKey20_0_6, case2PortKey20_0_7, True.intro⟩
#print axioms case2PortKeys20Part0

theorem case2PortValue20_1_0 : case2RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue20_1_0

theorem case2PortKey20_1_0 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey20_1_0

theorem case2PortValue20_1_1 : case2RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry59.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup59]
  decide +kernel
#print axioms case2PortValue20_1_1

theorem case2PortKey20_1_1 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey20_1_1

theorem case2PortValue20_1_2 : case2RowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry63.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup63]
  decide +kernel
#print axioms case2PortValue20_1_2

theorem case2PortKey20_1_2 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey20_1_2

theorem case2PortValue20_1_3 : case2RowOk ((20,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry68.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup68]
  decide +kernel
#print axioms case2PortValue20_1_3

theorem case2PortKey20_1_3 : decide (((20,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey20_1_3

theorem case2PortValue20_1_4 : case2RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry60.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup60]
  decide +kernel
#print axioms case2PortValue20_1_4

theorem case2PortKey20_1_4 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey20_1_4

theorem case2PortValue20_1_5 : case2RowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry64.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup64]
  decide +kernel
#print axioms case2PortValue20_1_5

theorem case2PortKey20_1_5 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey20_1_5

theorem case2PortValue20_1_6 : case2RowOk ((20,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry69.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup69]
  decide +kernel
#print axioms case2PortValue20_1_6

theorem case2PortKey20_1_6 : decide (((20,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey20_1_6

theorem case2PortValue20_1_7 : case2RowOk ((20,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry70.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup70]
  decide +kernel
#print axioms case2PortValue20_1_7

theorem case2PortKey20_1_7 : decide (((20,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey20_1_7

theorem case2PortValues20Part1 : case2R20Part1.all case2RowOk = true := by
  simp only [case2R20Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue20_1_0, case2PortValue20_1_1, case2PortValue20_1_2, case2PortValue20_1_3, case2PortValue20_1_4, case2PortValue20_1_5, case2PortValue20_1_6, case2PortValue20_1_7]
#print axioms case2PortValues20Part1

theorem case2PortKeys20Part1 : case2R20Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey20_1_0, case2PortKey20_1_1, case2PortKey20_1_2, case2PortKey20_1_3, case2PortKey20_1_4, case2PortKey20_1_5, case2PortKey20_1_6, case2PortKey20_1_7, True.intro⟩
#print axioms case2PortKeys20Part1

theorem case2PortValue20_2_0 : case2RowOk ((20,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry71.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup71]
  decide +kernel
#print axioms case2PortValue20_2_0

theorem case2PortKey20_2_0 : decide (((20,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey20_2_0

theorem case2PortValue20_2_1 : case2RowOk ((20,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry79.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup79]
  decide +kernel
#print axioms case2PortValue20_2_1

theorem case2PortKey20_2_1 : decide (((20,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey20_2_1

theorem case2PortValue20_2_2 : case2RowOk ((20,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry80.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup80]
  decide +kernel
#print axioms case2PortValue20_2_2

theorem case2PortKey20_2_2 : decide (((20,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem80)
#print axioms case2PortKey20_2_2

theorem case2PortValue20_2_3 : case2RowOk ((20,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry81.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup81]
  decide +kernel
#print axioms case2PortValue20_2_3

theorem case2PortKey20_2_3 : decide (((20,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem81)
#print axioms case2PortKey20_2_3

theorem case2PortValue20_2_4 : case2RowOk ((20,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry57.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup57]
  decide +kernel
#print axioms case2PortValue20_2_4

theorem case2PortKey20_2_4 : decide (((20,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey20_2_4

theorem case2PortValue20_2_5 : case2RowOk ((20,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry61.1)
    (case2LookupBlock case2BlockCache 20) = 0) = true
  rw [case2PortBLookup61]
  decide +kernel
#print axioms case2PortValue20_2_5

theorem case2PortKey20_2_5 : decide (((20,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey20_2_5

theorem case2PortValues20Part2 : case2R20Part2.all case2RowOk = true := by
  simp only [case2R20Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue20_2_0, case2PortValue20_2_1, case2PortValue20_2_2, case2PortValue20_2_3, case2PortValue20_2_4, case2PortValue20_2_5]
#print axioms case2PortValues20Part2

theorem case2PortKeys20Part2 : case2R20Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey20_2_0, case2PortKey20_2_1, case2PortKey20_2_2, case2PortKey20_2_3, case2PortKey20_2_4, case2PortKey20_2_5, True.intro⟩
#print axioms case2PortKeys20Part2

theorem case2PortValues20 : case2R20.all case2RowOk = true := by
  simp only [case2R20, List.all_append, Bool.true_and, case2PortValues20Part0, case2PortValues20Part1, case2PortValues20Part2]
#print axioms case2PortValues20

theorem case2PortKeys20 : case2R20.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20, List.all_append, Bool.true_and, case2PortKeys20Part0, case2PortKeys20Part1, case2PortKeys20Part2]
#print axioms case2PortKeys20

end Conjectures.Erdos.P931.FourThree
