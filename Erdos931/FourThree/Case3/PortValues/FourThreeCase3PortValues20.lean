module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue20_0_0 : case3RowOk ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue20_0_0

theorem case3PortKey20_0_0 : decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey20_0_0

theorem case3PortValue20_0_1 : case3RowOk ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue20_0_1

theorem case3PortKey20_0_1 : decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey20_0_1

theorem case3PortValue20_0_2 : case3RowOk ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue20_0_2

theorem case3PortKey20_0_2 : decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey20_0_2

theorem case3PortValue20_0_3 : case3RowOk ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue20_0_3

theorem case3PortKey20_0_3 : decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey20_0_3

theorem case3PortValue20_0_4 : case3RowOk ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue20_0_4

theorem case3PortKey20_0_4 : decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey20_0_4

theorem case3PortValue20_0_5 : case3RowOk ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue20_0_5

theorem case3PortKey20_0_5 : decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey20_0_5

theorem case3PortValue20_0_6 : case3RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue20_0_6

theorem case3PortKey20_0_6 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey20_0_6

theorem case3PortValue20_0_7 : case3RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue20_0_7

theorem case3PortKey20_0_7 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey20_0_7

theorem case3PortValues20Part0 : case3R20Part0.all case3RowOk = true := by
  simp only [case3R20Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue20_0_0, case3PortValue20_0_1, case3PortValue20_0_2, case3PortValue20_0_3, case3PortValue20_0_4, case3PortValue20_0_5, case3PortValue20_0_6, case3PortValue20_0_7]
#print axioms case3PortValues20Part0

theorem case3PortKeys20Part0 : case3R20Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R20Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey20_0_0, case3PortKey20_0_1, case3PortKey20_0_2, case3PortKey20_0_3, case3PortKey20_0_4, case3PortKey20_0_5, case3PortKey20_0_6, case3PortKey20_0_7, True.intro⟩
#print axioms case3PortKeys20Part0

theorem case3PortValue20_1_0 : case3RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue20_1_0

theorem case3PortKey20_1_0 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey20_1_0

theorem case3PortValue20_1_1 : case3RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue20_1_1

theorem case3PortKey20_1_1 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey20_1_1

theorem case3PortValue20_1_2 : case3RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue20_1_2

theorem case3PortKey20_1_2 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey20_1_2

theorem case3PortValue20_1_3 : case3RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue20_1_3

theorem case3PortKey20_1_3 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey20_1_3

theorem case3PortValue20_1_4 : case3RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue20_1_4

theorem case3PortKey20_1_4 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey20_1_4

theorem case3PortValue20_1_5 : case3RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue20_1_5

theorem case3PortKey20_1_5 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey20_1_5

theorem case3PortValue20_1_6 : case3RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 20) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue20_1_6

theorem case3PortKey20_1_6 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey20_1_6

theorem case3PortValues20Part1 : case3R20Part1.all case3RowOk = true := by
  simp only [case3R20Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue20_1_0, case3PortValue20_1_1, case3PortValue20_1_2, case3PortValue20_1_3, case3PortValue20_1_4, case3PortValue20_1_5, case3PortValue20_1_6]
#print axioms case3PortValues20Part1

theorem case3PortKeys20Part1 : case3R20Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R20Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey20_1_0, case3PortKey20_1_1, case3PortKey20_1_2, case3PortKey20_1_3, case3PortKey20_1_4, case3PortKey20_1_5, case3PortKey20_1_6, True.intro⟩
#print axioms case3PortKeys20Part1

theorem case3PortValues20 : case3R20.all case3RowOk = true := by
  simp only [case3R20, List.all_append, Bool.true_and, case3PortValues20Part0, case3PortValues20Part1]
#print axioms case3PortValues20

theorem case3PortKeys20 : case3R20.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R20, List.all_append, Bool.true_and, case3PortKeys20Part0, case3PortKeys20Part1]
#print axioms case3PortKeys20

end Conjectures.Erdos.P931.FourThree
