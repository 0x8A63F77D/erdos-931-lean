module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue36_0_0 : case3RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue36_0_0

theorem case3PortKey36_0_0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey36_0_0

theorem case3PortValue36_0_1 : case3RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue36_0_1

theorem case3PortKey36_0_1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey36_0_1

theorem case3PortValue36_0_2 : case3RowOk ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue36_0_2

theorem case3PortKey36_0_2 : decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey36_0_2

theorem case3PortValue36_0_3 : case3RowOk ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue36_0_3

theorem case3PortKey36_0_3 : decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey36_0_3

theorem case3PortValue36_0_4 : case3RowOk ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue36_0_4

theorem case3PortKey36_0_4 : decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey36_0_4

theorem case3PortValue36_0_5 : case3RowOk ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue36_0_5

theorem case3PortKey36_0_5 : decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey36_0_5

theorem case3PortValue36_0_6 : case3RowOk ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue36_0_6

theorem case3PortKey36_0_6 : decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey36_0_6

theorem case3PortValue36_0_7 : case3RowOk ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue36_0_7

theorem case3PortKey36_0_7 : decide (((36,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey36_0_7

theorem case3PortValues36Part0 : case3R36Part0.all case3RowOk = true := by
  simp only [case3R36Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue36_0_0, case3PortValue36_0_1, case3PortValue36_0_2, case3PortValue36_0_3, case3PortValue36_0_4, case3PortValue36_0_5, case3PortValue36_0_6, case3PortValue36_0_7]
#print axioms case3PortValues36Part0

theorem case3PortKeys36Part0 : case3R36Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R36Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey36_0_0, case3PortKey36_0_1, case3PortKey36_0_2, case3PortKey36_0_3, case3PortKey36_0_4, case3PortKey36_0_5, case3PortKey36_0_6, case3PortKey36_0_7, True.intro⟩
#print axioms case3PortKeys36Part0

theorem case3PortValue36_1_0 : case3RowOk ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue36_1_0

theorem case3PortKey36_1_0 : decide (((36,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey36_1_0

theorem case3PortValues36Part1 : case3R36Part1.all case3RowOk = true := by
  simp only [case3R36Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue36_1_0]
#print axioms case3PortValues36Part1

theorem case3PortKeys36Part1 : case3R36Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R36Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey36_1_0, True.intro⟩
#print axioms case3PortKeys36Part1

theorem case3PortValues36 : case3R36.all case3RowOk = true := by
  simp only [case3R36, List.all_append, Bool.true_and, case3PortValues36Part0, case3PortValues36Part1]
#print axioms case3PortValues36

theorem case3PortKeys36 : case3R36.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R36, List.all_append, Bool.true_and, case3PortKeys36Part0, case3PortKeys36Part1]
#print axioms case3PortKeys36

end Conjectures.Erdos.P931.FourThree
