module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue26_0_0 : case2RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue26_0_0

theorem case2PortKey26_0_0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey26_0_0

theorem case2PortValue26_0_1 : case2RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue26_0_1

theorem case2PortKey26_0_1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey26_0_1

theorem case2PortValue26_0_2 : case2RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue26_0_2

theorem case2PortKey26_0_2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey26_0_2

theorem case2PortValue26_0_3 : case2RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue26_0_3

theorem case2PortKey26_0_3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey26_0_3

theorem case2PortValue26_0_4 : case2RowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry58.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup58]
  decide +kernel
#print axioms case2PortValue26_0_4

theorem case2PortKey26_0_4 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey26_0_4

theorem case2PortValue26_0_5 : case2RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue26_0_5

theorem case2PortKey26_0_5 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey26_0_5

theorem case2PortValue26_0_6 : case2RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue26_0_6

theorem case2PortKey26_0_6 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey26_0_6

theorem case2PortValue26_0_7 : case2RowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry59.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup59]
  decide +kernel
#print axioms case2PortValue26_0_7

theorem case2PortKey26_0_7 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey26_0_7

theorem case2PortValues26Part0 : case2R26Part0.all case2RowOk = true := by
  simp only [case2R26Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue26_0_0, case2PortValue26_0_1, case2PortValue26_0_2, case2PortValue26_0_3, case2PortValue26_0_4, case2PortValue26_0_5, case2PortValue26_0_6, case2PortValue26_0_7]
#print axioms case2PortValues26Part0

theorem case2PortKeys26Part0 : case2R26Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R26Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey26_0_0, case2PortKey26_0_1, case2PortKey26_0_2, case2PortKey26_0_3, case2PortKey26_0_4, case2PortKey26_0_5, case2PortKey26_0_6, case2PortKey26_0_7, True.intro⟩
#print axioms case2PortKeys26Part0

theorem case2PortValue26_1_0 : case2RowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry60.1)
    (case2LookupBlock case2BlockCache 26) = 0) = true
  rw [case2PortBLookup60]
  decide +kernel
#print axioms case2PortValue26_1_0

theorem case2PortKey26_1_0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey26_1_0

theorem case2PortValues26Part1 : case2R26Part1.all case2RowOk = true := by
  simp only [case2R26Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue26_1_0]
#print axioms case2PortValues26Part1

theorem case2PortKeys26Part1 : case2R26Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R26Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey26_1_0, True.intro⟩
#print axioms case2PortKeys26Part1

theorem case2PortValues26 : case2R26.all case2RowOk = true := by
  simp only [case2R26, List.all_append, Bool.true_and, case2PortValues26Part0, case2PortValues26Part1]
#print axioms case2PortValues26

theorem case2PortKeys26 : case2R26.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R26, List.all_append, Bool.true_and, case2PortKeys26Part0, case2PortKeys26Part1]
#print axioms case2PortKeys26

end Conjectures.Erdos.P931.FourThree
