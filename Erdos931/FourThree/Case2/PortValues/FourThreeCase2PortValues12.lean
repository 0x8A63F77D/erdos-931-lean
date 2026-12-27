module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue12_0_0 : case2RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue12_0_0

theorem case2PortKey12_0_0 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey12_0_0

theorem case2PortValue12_0_1 : case2RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue12_0_1

theorem case2PortKey12_0_1 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey12_0_1

theorem case2PortValue12_0_2 : case2RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue12_0_2

theorem case2PortKey12_0_2 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey12_0_2

theorem case2PortValue12_0_3 : case2RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue12_0_3

theorem case2PortKey12_0_3 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey12_0_3

theorem case2PortValue12_0_4 : case2RowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry58.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup58]
  decide +kernel
#print axioms case2PortValue12_0_4

theorem case2PortKey12_0_4 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey12_0_4

theorem case2PortValue12_0_5 : case2RowOk ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry62.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup62]
  decide +kernel
#print axioms case2PortValue12_0_5

theorem case2PortKey12_0_5 : decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey12_0_5

theorem case2PortValue12_0_6 : case2RowOk ((12,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry67.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup67]
  decide +kernel
#print axioms case2PortValue12_0_6

theorem case2PortKey12_0_6 : decide (((12,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey12_0_6

theorem case2PortValue12_0_7 : case2RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue12_0_7

theorem case2PortKey12_0_7 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey12_0_7

theorem case2PortValues12Part0 : case2R12Part0.all case2RowOk = true := by
  simp only [case2R12Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue12_0_0, case2PortValue12_0_1, case2PortValue12_0_2, case2PortValue12_0_3, case2PortValue12_0_4, case2PortValue12_0_5, case2PortValue12_0_6, case2PortValue12_0_7]
#print axioms case2PortValues12Part0

theorem case2PortKeys12Part0 : case2R12Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey12_0_0, case2PortKey12_0_1, case2PortKey12_0_2, case2PortKey12_0_3, case2PortKey12_0_4, case2PortKey12_0_5, case2PortKey12_0_6, case2PortKey12_0_7, True.intro⟩
#print axioms case2PortKeys12Part0

theorem case2PortValue12_1_0 : case2RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue12_1_0

theorem case2PortKey12_1_0 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey12_1_0

theorem case2PortValue12_1_1 : case2RowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry59.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup59]
  decide +kernel
#print axioms case2PortValue12_1_1

theorem case2PortKey12_1_1 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey12_1_1

theorem case2PortValue12_1_2 : case2RowOk ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry63.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup63]
  decide +kernel
#print axioms case2PortValue12_1_2

theorem case2PortKey12_1_2 : decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey12_1_2

theorem case2PortValue12_1_3 : case2RowOk ((12,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry68.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup68]
  decide +kernel
#print axioms case2PortValue12_1_3

theorem case2PortKey12_1_3 : decide (((12,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey12_1_3

theorem case2PortValue12_1_4 : case2RowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry60.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup60]
  decide +kernel
#print axioms case2PortValue12_1_4

theorem case2PortKey12_1_4 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey12_1_4

theorem case2PortValue12_1_5 : case2RowOk ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry64.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup64]
  decide +kernel
#print axioms case2PortValue12_1_5

theorem case2PortKey12_1_5 : decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey12_1_5

theorem case2PortValue12_1_6 : case2RowOk ((12,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry69.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup69]
  decide +kernel
#print axioms case2PortValue12_1_6

theorem case2PortKey12_1_6 : decide (((12,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey12_1_6

theorem case2PortValue12_1_7 : case2RowOk ((12,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry70.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup70]
  decide +kernel
#print axioms case2PortValue12_1_7

theorem case2PortKey12_1_7 : decide (((12,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey12_1_7

theorem case2PortValues12Part1 : case2R12Part1.all case2RowOk = true := by
  simp only [case2R12Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue12_1_0, case2PortValue12_1_1, case2PortValue12_1_2, case2PortValue12_1_3, case2PortValue12_1_4, case2PortValue12_1_5, case2PortValue12_1_6, case2PortValue12_1_7]
#print axioms case2PortValues12Part1

theorem case2PortKeys12Part1 : case2R12Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey12_1_0, case2PortKey12_1_1, case2PortKey12_1_2, case2PortKey12_1_3, case2PortKey12_1_4, case2PortKey12_1_5, case2PortKey12_1_6, case2PortKey12_1_7, True.intro⟩
#print axioms case2PortKeys12Part1

theorem case2PortValue12_2_0 : case2RowOk ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry71.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup71]
  decide +kernel
#print axioms case2PortValue12_2_0

theorem case2PortKey12_2_0 : decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey12_2_0

theorem case2PortValue12_2_1 : case2RowOk ((12,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry79.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup79]
  decide +kernel
#print axioms case2PortValue12_2_1

theorem case2PortKey12_2_1 : decide (((12,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey12_2_1

theorem case2PortValue12_2_2 : case2RowOk ((12,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry57.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup57]
  decide +kernel
#print axioms case2PortValue12_2_2

theorem case2PortKey12_2_2 : decide (((12,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey12_2_2

theorem case2PortValue12_2_3 : case2RowOk ((12,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry61.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup61]
  decide +kernel
#print axioms case2PortValue12_2_3

theorem case2PortKey12_2_3 : decide (((12,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey12_2_3

theorem case2PortValue12_2_4 : case2RowOk ((12,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry65.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup65]
  decide +kernel
#print axioms case2PortValue12_2_4

theorem case2PortKey12_2_4 : decide (((12,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey12_2_4

theorem case2PortValue12_2_5 : case2RowOk ((12,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry66.1)
    (case2LookupBlock case2BlockCache 12) = 0) = true
  rw [case2PortBLookup66]
  decide +kernel
#print axioms case2PortValue12_2_5

theorem case2PortKey12_2_5 : decide (((12,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey12_2_5

theorem case2PortValues12Part2 : case2R12Part2.all case2RowOk = true := by
  simp only [case2R12Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue12_2_0, case2PortValue12_2_1, case2PortValue12_2_2, case2PortValue12_2_3, case2PortValue12_2_4, case2PortValue12_2_5]
#print axioms case2PortValues12Part2

theorem case2PortKeys12Part2 : case2R12Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey12_2_0, case2PortKey12_2_1, case2PortKey12_2_2, case2PortKey12_2_3, case2PortKey12_2_4, case2PortKey12_2_5, True.intro⟩
#print axioms case2PortKeys12Part2

theorem case2PortValues12 : case2R12.all case2RowOk = true := by
  simp only [case2R12, List.all_append, Bool.true_and, case2PortValues12Part0, case2PortValues12Part1, case2PortValues12Part2]
#print axioms case2PortValues12

theorem case2PortKeys12 : case2R12.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12, List.all_append, Bool.true_and, case2PortKeys12Part0, case2PortKeys12Part1, case2PortKeys12Part2]
#print axioms case2PortKeys12

end Conjectures.Erdos.P931.FourThree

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

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue14_0_0 : case2RowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue14_0_0

theorem case2PortKey14_0_0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey14_0_0

theorem case2PortValue14_0_1 : case2RowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue14_0_1

theorem case2PortKey14_0_1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey14_0_1

theorem case2PortValue14_0_2 : case2RowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue14_0_2

theorem case2PortKey14_0_2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey14_0_2

theorem case2PortValue14_0_3 : case2RowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue14_0_3

theorem case2PortKey14_0_3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey14_0_3

theorem case2PortValue14_0_4 : case2RowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue14_0_4

theorem case2PortKey14_0_4 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey14_0_4

theorem case2PortValue14_0_5 : case2RowOk ((14,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry5.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup5]
  decide +kernel
#print axioms case2PortValue14_0_5

theorem case2PortKey14_0_5 : decide (((14,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey14_0_5

theorem case2PortValue14_0_6 : case2RowOk ((14,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry6.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup6]
  decide +kernel
#print axioms case2PortValue14_0_6

theorem case2PortKey14_0_6 : decide (((14,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey14_0_6

theorem case2PortValue14_0_7 : case2RowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue14_0_7

theorem case2PortKey14_0_7 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey14_0_7

theorem case2PortValues14Part0 : case2R14Part0.all case2RowOk = true := by
  simp only [case2R14Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue14_0_0, case2PortValue14_0_1, case2PortValue14_0_2, case2PortValue14_0_3, case2PortValue14_0_4, case2PortValue14_0_5, case2PortValue14_0_6, case2PortValue14_0_7]
#print axioms case2PortValues14Part0

theorem case2PortKeys14Part0 : case2R14Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey14_0_0, case2PortKey14_0_1, case2PortKey14_0_2, case2PortKey14_0_3, case2PortKey14_0_4, case2PortKey14_0_5, case2PortKey14_0_6, case2PortKey14_0_7, True.intro⟩
#print axioms case2PortKeys14Part0

theorem case2PortValue14_1_0 : case2RowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue14_1_0

theorem case2PortKey14_1_0 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey14_1_0

theorem case2PortValue14_1_1 : case2RowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue14_1_1

theorem case2PortKey14_1_1 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey14_1_1

theorem case2PortValue14_1_2 : case2RowOk ((14,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry12.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup12]
  decide +kernel
#print axioms case2PortValue14_1_2

theorem case2PortKey14_1_2 : decide (((14,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey14_1_2

theorem case2PortValue14_1_3 : case2RowOk ((14,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry13.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup13]
  decide +kernel
#print axioms case2PortValue14_1_3

theorem case2PortKey14_1_3 : decide (((14,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey14_1_3

theorem case2PortValue14_1_4 : case2RowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue14_1_4

theorem case2PortKey14_1_4 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey14_1_4

theorem case2PortValue14_1_5 : case2RowOk ((14,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry17.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup17]
  decide +kernel
#print axioms case2PortValue14_1_5

theorem case2PortKey14_1_5 : decide (((14,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey14_1_5

theorem case2PortValue14_1_6 : case2RowOk ((14,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry18.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup18]
  decide +kernel
#print axioms case2PortValue14_1_6

theorem case2PortKey14_1_6 : decide (((14,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey14_1_6

theorem case2PortValue14_1_7 : case2RowOk ((14,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry21.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup21]
  decide +kernel
#print axioms case2PortValue14_1_7

theorem case2PortKey14_1_7 : decide (((14,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey14_1_7

theorem case2PortValues14Part1 : case2R14Part1.all case2RowOk = true := by
  simp only [case2R14Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue14_1_0, case2PortValue14_1_1, case2PortValue14_1_2, case2PortValue14_1_3, case2PortValue14_1_4, case2PortValue14_1_5, case2PortValue14_1_6, case2PortValue14_1_7]
#print axioms case2PortValues14Part1

theorem case2PortKeys14Part1 : case2R14Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey14_1_0, case2PortKey14_1_1, case2PortKey14_1_2, case2PortKey14_1_3, case2PortKey14_1_4, case2PortKey14_1_5, case2PortKey14_1_6, case2PortKey14_1_7, True.intro⟩
#print axioms case2PortKeys14Part1

theorem case2PortValue14_2_0 : case2RowOk ((14,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry25.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup25]
  decide +kernel
#print axioms case2PortValue14_2_0

theorem case2PortKey14_2_0 : decide (((14,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey14_2_0

theorem case2PortValue14_2_1 : case2RowOk ((14,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry26.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup26]
  decide +kernel
#print axioms case2PortValue14_2_1

theorem case2PortKey14_2_1 : decide (((14,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey14_2_1

theorem case2PortValue14_2_2 : case2RowOk ((14,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry27.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup27]
  decide +kernel
#print axioms case2PortValue14_2_2

theorem case2PortKey14_2_2 : decide (((14,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem27)
#print axioms case2PortKey14_2_2

theorem case2PortValue14_2_3 : case2RowOk ((14,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry30.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup30]
  decide +kernel
#print axioms case2PortValue14_2_3

theorem case2PortKey14_2_3 : decide (((14,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem30)
#print axioms case2PortKey14_2_3

theorem case2PortValue14_2_4 : case2RowOk ((14,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry35.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup35]
  decide +kernel
#print axioms case2PortValue14_2_4

theorem case2PortKey14_2_4 : decide (((14,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey14_2_4

theorem case2PortValue14_2_5 : case2RowOk ((14,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry36.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup36]
  decide +kernel
#print axioms case2PortValue14_2_5

theorem case2PortKey14_2_5 : decide (((14,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey14_2_5

theorem case2PortValue14_2_6 : case2RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 14) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue14_2_6

theorem case2PortKey14_2_6 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey14_2_6

theorem case2PortValues14Part2 : case2R14Part2.all case2RowOk = true := by
  simp only [case2R14Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue14_2_0, case2PortValue14_2_1, case2PortValue14_2_2, case2PortValue14_2_3, case2PortValue14_2_4, case2PortValue14_2_5, case2PortValue14_2_6]
#print axioms case2PortValues14Part2

theorem case2PortKeys14Part2 : case2R14Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey14_2_0, case2PortKey14_2_1, case2PortKey14_2_2, case2PortKey14_2_3, case2PortKey14_2_4, case2PortKey14_2_5, case2PortKey14_2_6, True.intro⟩
#print axioms case2PortKeys14Part2

theorem case2PortValues14 : case2R14.all case2RowOk = true := by
  simp only [case2R14, List.all_append, Bool.true_and, case2PortValues14Part0, case2PortValues14Part1, case2PortValues14Part2]
#print axioms case2PortValues14

theorem case2PortKeys14 : case2R14.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14, List.all_append, Bool.true_and, case2PortKeys14Part0, case2PortKeys14Part1, case2PortKeys14Part2]
#print axioms case2PortKeys14

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue15_0_0 : case2RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue15_0_0

theorem case2PortKey15_0_0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey15_0_0

theorem case2PortValue15_0_1 : case2RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue15_0_1

theorem case2PortKey15_0_1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey15_0_1

theorem case2PortValue15_0_2 : case2RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue15_0_2

theorem case2PortKey15_0_2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey15_0_2

theorem case2PortValue15_0_3 : case2RowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue15_0_3

theorem case2PortKey15_0_3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey15_0_3

theorem case2PortValue15_0_4 : case2RowOk ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue15_0_4

theorem case2PortKey15_0_4 : decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey15_0_4

theorem case2PortValue15_0_5 : case2RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue15_0_5

theorem case2PortKey15_0_5 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey15_0_5

theorem case2PortValue15_0_6 : case2RowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue15_0_6

theorem case2PortKey15_0_6 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey15_0_6

theorem case2PortValue15_0_7 : case2RowOk ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue15_0_7

theorem case2PortKey15_0_7 : decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey15_0_7

theorem case2PortValues15Part0 : case2R15Part0.all case2RowOk = true := by
  simp only [case2R15Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue15_0_0, case2PortValue15_0_1, case2PortValue15_0_2, case2PortValue15_0_3, case2PortValue15_0_4, case2PortValue15_0_5, case2PortValue15_0_6, case2PortValue15_0_7]
#print axioms case2PortValues15Part0

theorem case2PortKeys15Part0 : case2R15Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey15_0_0, case2PortKey15_0_1, case2PortKey15_0_2, case2PortKey15_0_3, case2PortKey15_0_4, case2PortKey15_0_5, case2PortKey15_0_6, case2PortKey15_0_7, True.intro⟩
#print axioms case2PortKeys15Part0

theorem case2PortValue15_1_0 : case2RowOk ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue15_1_0

theorem case2PortKey15_1_0 : decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey15_1_0

theorem case2PortValue15_1_1 : case2RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue15_1_1

theorem case2PortKey15_1_1 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey15_1_1

theorem case2PortValue15_1_2 : case2RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 15) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue15_1_2

theorem case2PortKey15_1_2 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey15_1_2

theorem case2PortValues15Part1 : case2R15Part1.all case2RowOk = true := by
  simp only [case2R15Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue15_1_0, case2PortValue15_1_1, case2PortValue15_1_2]
#print axioms case2PortValues15Part1

theorem case2PortKeys15Part1 : case2R15Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey15_1_0, case2PortKey15_1_1, case2PortKey15_1_2, True.intro⟩
#print axioms case2PortKeys15Part1

theorem case2PortValues15 : case2R15.all case2RowOk = true := by
  simp only [case2R15, List.all_append, Bool.true_and, case2PortValues15Part0, case2PortValues15Part1]
#print axioms case2PortValues15

theorem case2PortKeys15 : case2R15.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15, List.all_append, Bool.true_and, case2PortKeys15Part0, case2PortKeys15Part1]
#print axioms case2PortKeys15

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue16_0_0 : case2RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue16_0_0

theorem case2PortKey16_0_0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey16_0_0

theorem case2PortValue16_0_1 : case2RowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue16_0_1

theorem case2PortKey16_0_1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey16_0_1

theorem case2PortValue16_0_2 : case2RowOk ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue16_0_2

theorem case2PortKey16_0_2 : decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey16_0_2

theorem case2PortValue16_0_3 : case2RowOk ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue16_0_3

theorem case2PortKey16_0_3 : decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey16_0_3

theorem case2PortValue16_0_4 : case2RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue16_0_4

theorem case2PortKey16_0_4 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey16_0_4

theorem case2PortValue16_0_5 : case2RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue16_0_5

theorem case2PortKey16_0_5 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey16_0_5

theorem case2PortValue16_0_6 : case2RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue16_0_6

theorem case2PortKey16_0_6 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey16_0_6

theorem case2PortValue16_0_7 : case2RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 16) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue16_0_7

theorem case2PortKey16_0_7 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey16_0_7

theorem case2PortValues16Part0 : case2R16Part0.all case2RowOk = true := by
  simp only [case2R16Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue16_0_0, case2PortValue16_0_1, case2PortValue16_0_2, case2PortValue16_0_3, case2PortValue16_0_4, case2PortValue16_0_5, case2PortValue16_0_6, case2PortValue16_0_7]
#print axioms case2PortValues16Part0

theorem case2PortKeys16Part0 : case2R16Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R16Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey16_0_0, case2PortKey16_0_1, case2PortKey16_0_2, case2PortKey16_0_3, case2PortKey16_0_4, case2PortKey16_0_5, case2PortKey16_0_6, case2PortKey16_0_7, True.intro⟩
#print axioms case2PortKeys16Part0

theorem case2PortValues16 : case2R16.all case2RowOk = true := case2PortValues16Part0
#print axioms case2PortValues16

theorem case2PortKeys16 : case2R16.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys16Part0
#print axioms case2PortKeys16

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue17_0_0 : case2RowOk ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue17_0_0

theorem case2PortKey17_0_0 : decide (((17,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey17_0_0

theorem case2PortValue17_0_1 : case2RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue17_0_1

theorem case2PortKey17_0_1 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey17_0_1

theorem case2PortValue17_0_2 : case2RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue17_0_2

theorem case2PortKey17_0_2 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey17_0_2

theorem case2PortValue17_0_3 : case2RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue17_0_3

theorem case2PortKey17_0_3 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey17_0_3

theorem case2PortValue17_0_4 : case2RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue17_0_4

theorem case2PortKey17_0_4 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey17_0_4

theorem case2PortValue17_0_5 : case2RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue17_0_5

theorem case2PortKey17_0_5 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey17_0_5

theorem case2PortValue17_0_6 : case2RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 17) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue17_0_6

theorem case2PortKey17_0_6 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey17_0_6

theorem case2PortValues17Part0 : case2R17Part0.all case2RowOk = true := by
  simp only [case2R17Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue17_0_0, case2PortValue17_0_1, case2PortValue17_0_2, case2PortValue17_0_3, case2PortValue17_0_4, case2PortValue17_0_5, case2PortValue17_0_6]
#print axioms case2PortValues17Part0

theorem case2PortKeys17Part0 : case2R17Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R17Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey17_0_0, case2PortKey17_0_1, case2PortKey17_0_2, case2PortKey17_0_3, case2PortKey17_0_4, case2PortKey17_0_5, case2PortKey17_0_6, True.intro⟩
#print axioms case2PortKeys17Part0

theorem case2PortValues17 : case2R17.all case2RowOk = true := case2PortValues17Part0
#print axioms case2PortValues17

theorem case2PortKeys17 : case2R17.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys17Part0
#print axioms case2PortKeys17

end Conjectures.Erdos.P931.FourThree
