module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue26_0_0 : case3RowOk ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue26_0_0

theorem case3PortKey26_0_0 : decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey26_0_0

theorem case3PortValue26_0_1 : case3RowOk ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue26_0_1

theorem case3PortKey26_0_1 : decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey26_0_1

theorem case3PortValue26_0_2 : case3RowOk ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue26_0_2

theorem case3PortKey26_0_2 : decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey26_0_2

theorem case3PortValue26_0_3 : case3RowOk ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue26_0_3

theorem case3PortKey26_0_3 : decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey26_0_3

theorem case3PortValue26_0_4 : case3RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue26_0_4

theorem case3PortKey26_0_4 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey26_0_4

theorem case3PortValue26_0_5 : case3RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue26_0_5

theorem case3PortKey26_0_5 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey26_0_5

theorem case3PortValue26_0_6 : case3RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue26_0_6

theorem case3PortKey26_0_6 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey26_0_6

theorem case3PortValue26_0_7 : case3RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue26_0_7

theorem case3PortKey26_0_7 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey26_0_7

theorem case3PortValues26Part0 : case3R26Part0.all case3RowOk = true := by
  simp only [case3R26Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue26_0_0, case3PortValue26_0_1, case3PortValue26_0_2, case3PortValue26_0_3, case3PortValue26_0_4, case3PortValue26_0_5, case3PortValue26_0_6, case3PortValue26_0_7]
#print axioms case3PortValues26Part0

theorem case3PortKeys26Part0 : case3R26Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R26Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey26_0_0, case3PortKey26_0_1, case3PortKey26_0_2, case3PortKey26_0_3, case3PortKey26_0_4, case3PortKey26_0_5, case3PortKey26_0_6, case3PortKey26_0_7, True.intro⟩
#print axioms case3PortKeys26Part0

theorem case3PortValue26_1_0 : case3RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue26_1_0

theorem case3PortKey26_1_0 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey26_1_0

theorem case3PortValue26_1_1 : case3RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 26) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue26_1_1

theorem case3PortKey26_1_1 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey26_1_1

theorem case3PortValues26Part1 : case3R26Part1.all case3RowOk = true := by
  simp only [case3R26Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue26_1_0, case3PortValue26_1_1]
#print axioms case3PortValues26Part1

theorem case3PortKeys26Part1 : case3R26Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R26Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey26_1_0, case3PortKey26_1_1, True.intro⟩
#print axioms case3PortKeys26Part1

theorem case3PortValues26 : case3R26.all case3RowOk = true := by
  simp only [case3R26, List.all_append, Bool.true_and, case3PortValues26Part0, case3PortValues26Part1]
#print axioms case3PortValues26

theorem case3PortKeys26 : case3R26.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R26, List.all_append, Bool.true_and, case3PortKeys26Part0, case3PortKeys26Part1]
#print axioms case3PortKeys26

end Conjectures.Erdos.P931.FourThree
