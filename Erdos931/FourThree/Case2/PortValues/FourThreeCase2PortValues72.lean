module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue72_0_0 : case2RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue72_0_0

theorem case2PortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey72_0_0

theorem case2PortValue72_0_1 : case2RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue72_0_1

theorem case2PortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey72_0_1

theorem case2PortValue72_0_2 : case2RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue72_0_2

theorem case2PortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey72_0_2

theorem case2PortValue72_0_3 : case2RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue72_0_3

theorem case2PortKey72_0_3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey72_0_3

theorem case2PortValue72_0_4 : case2RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue72_0_4

theorem case2PortKey72_0_4 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey72_0_4

theorem case2PortValue72_0_5 : case2RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue72_0_5

theorem case2PortKey72_0_5 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey72_0_5

theorem case2PortValue72_0_6 : case2RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue72_0_6

theorem case2PortKey72_0_6 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey72_0_6

theorem case2PortValue72_0_7 : case2RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue72_0_7

theorem case2PortKey72_0_7 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey72_0_7

theorem case2PortValues72Part0 : case2R72Part0.all case2RowOk = true := by
  simp only [case2R72Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue72_0_0, case2PortValue72_0_1, case2PortValue72_0_2, case2PortValue72_0_3, case2PortValue72_0_4, case2PortValue72_0_5, case2PortValue72_0_6, case2PortValue72_0_7]
#print axioms case2PortValues72Part0

theorem case2PortKeys72Part0 : case2R72Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey72_0_0, case2PortKey72_0_1, case2PortKey72_0_2, case2PortKey72_0_3, case2PortKey72_0_4, case2PortKey72_0_5, case2PortKey72_0_6, case2PortKey72_0_7, True.intro⟩
#print axioms case2PortKeys72Part0

theorem case2PortValue72_1_0 : case2RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue72_1_0

theorem case2PortKey72_1_0 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey72_1_0

theorem case2PortValue72_1_1 : case2RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry157.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue72_1_1

theorem case2PortKey72_1_1 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey72_1_1

theorem case2PortValue72_1_2 : case2RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue72_1_2

theorem case2PortKey72_1_2 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey72_1_2

theorem case2PortValue72_1_3 : case2RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry158.1)
    (case2LookupBlock case2BlockCache 72) = 0) = true
  rw [case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue72_1_3

theorem case2PortKey72_1_3 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey72_1_3

theorem case2PortValues72Part1 : case2R72Part1.all case2RowOk = true := by
  simp only [case2R72Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue72_1_0, case2PortValue72_1_1, case2PortValue72_1_2, case2PortValue72_1_3]
#print axioms case2PortValues72Part1

theorem case2PortKeys72Part1 : case2R72Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey72_1_0, case2PortKey72_1_1, case2PortKey72_1_2, case2PortKey72_1_3, True.intro⟩
#print axioms case2PortKeys72Part1

theorem case2PortValues72 : case2R72.all case2RowOk = true := by
  simp only [case2R72, List.all_append, Bool.true_and, case2PortValues72Part0, case2PortValues72Part1]
#print axioms case2PortValues72

theorem case2PortKeys72 : case2R72.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72, List.all_append, Bool.true_and, case2PortKeys72Part0, case2PortKeys72Part1]
#print axioms case2PortKeys72

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue73_0_0 : case2RowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case2RowKey) = case2BEntry102.1 from rfl, case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue73_0_0

theorem case2PortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey73_0_0

theorem case2PortValue73_0_1 : case2RowOk ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case2RowKey) = case2BEntry103.1 from rfl, case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue73_0_1

theorem case2PortKey73_0_1 : decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey73_0_1

theorem case2PortValue73_0_2 : case2RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue73_0_2

theorem case2PortKey73_0_2 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey73_0_2

theorem case2PortValue73_0_3 : case2RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue73_0_3

theorem case2PortKey73_0_3 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey73_0_3

theorem case2PortValue73_0_4 : case2RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue73_0_4

theorem case2PortKey73_0_4 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey73_0_4

theorem case2PortValue73_0_5 : case2RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue73_0_5

theorem case2PortKey73_0_5 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey73_0_5

theorem case2PortValue73_0_6 : case2RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue73_0_6

theorem case2PortKey73_0_6 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey73_0_6

theorem case2PortValue73_0_7 : case2RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue73_0_7

theorem case2PortKey73_0_7 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey73_0_7

theorem case2PortValues73Part0 : case2R73Part0.all case2RowOk = true := by
  simp only [case2R73Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue73_0_0, case2PortValue73_0_1, case2PortValue73_0_2, case2PortValue73_0_3, case2PortValue73_0_4, case2PortValue73_0_5, case2PortValue73_0_6, case2PortValue73_0_7]
#print axioms case2PortValues73Part0

theorem case2PortKeys73Part0 : case2R73Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey73_0_0, case2PortKey73_0_1, case2PortKey73_0_2, case2PortKey73_0_3, case2PortKey73_0_4, case2PortKey73_0_5, case2PortKey73_0_6, case2PortKey73_0_7, True.intro⟩
#print axioms case2PortKeys73Part0

theorem case2PortValue73_1_0 : case2RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue73_1_0

theorem case2PortKey73_1_0 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey73_1_0

theorem case2PortValue73_1_1 : case2RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue73_1_1

theorem case2PortKey73_1_1 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey73_1_1

theorem case2PortValue73_1_2 : case2RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue73_1_2

theorem case2PortKey73_1_2 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey73_1_2

theorem case2PortValue73_1_3 : case2RowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case2RowKey) = case2BEntry159.1 from rfl, case2PortBLookup159]
  decide +kernel
#print axioms case2PortValue73_1_3

theorem case2PortKey73_1_3 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey73_1_3

theorem case2PortValues73Part1 : case2R73Part1.all case2RowOk = true := by
  simp only [case2R73Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue73_1_0, case2PortValue73_1_1, case2PortValue73_1_2, case2PortValue73_1_3]
#print axioms case2PortValues73Part1

theorem case2PortKeys73Part1 : case2R73Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey73_1_0, case2PortKey73_1_1, case2PortKey73_1_2, case2PortKey73_1_3, True.intro⟩
#print axioms case2PortKeys73Part1

theorem case2PortValues73 : case2R73.all case2RowOk = true := by
  simp only [case2R73, List.all_append, Bool.true_and, case2PortValues73Part0, case2PortValues73Part1]
#print axioms case2PortValues73

theorem case2PortKeys73 : case2R73.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R73, List.all_append, Bool.true_and, case2PortKeys73Part0, case2PortKeys73Part1]
#print axioms case2PortKeys73

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue74_0_0 : case2RowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue74_0_0

theorem case2PortKey74_0_0 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey74_0_0

theorem case2PortValue74_0_1 : case2RowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue74_0_1

theorem case2PortKey74_0_1 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey74_0_1

theorem case2PortValue74_0_2 : case2RowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue74_0_2

theorem case2PortKey74_0_2 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey74_0_2

theorem case2PortValue74_0_3 : case2RowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue74_0_3

theorem case2PortKey74_0_3 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey74_0_3

theorem case2PortValue74_0_4 : case2RowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue74_0_4

theorem case2PortKey74_0_4 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey74_0_4

theorem case2PortValue74_0_5 : case2RowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case2RowKey) = case2BEntry164.1 from rfl, case2PortBLookup164]
  decide +kernel
#print axioms case2PortValue74_0_5

theorem case2PortKey74_0_5 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey74_0_5

theorem case2PortValue74_0_6 : case2RowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue74_0_6

theorem case2PortKey74_0_6 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey74_0_6

theorem case2PortValue74_0_7 : case2RowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue74_0_7

theorem case2PortKey74_0_7 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey74_0_7

theorem case2PortValues74Part0 : case2R74Part0.all case2RowOk = true := by
  simp only [case2R74Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue74_0_0, case2PortValue74_0_1, case2PortValue74_0_2, case2PortValue74_0_3, case2PortValue74_0_4, case2PortValue74_0_5, case2PortValue74_0_6, case2PortValue74_0_7]
#print axioms case2PortValues74Part0

theorem case2PortKeys74Part0 : case2R74Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R74Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey74_0_0, case2PortKey74_0_1, case2PortKey74_0_2, case2PortKey74_0_3, case2PortKey74_0_4, case2PortKey74_0_5, case2PortKey74_0_6, case2PortKey74_0_7, True.intro⟩
#print axioms case2PortKeys74Part0

theorem case2PortValue74_1_0 : case2RowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue74_1_0

theorem case2PortKey74_1_0 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey74_1_0

theorem case2PortValue74_1_1 : case2RowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case2RowKey) = case2BEntry165.1 from rfl, case2PortBLookup165]
  decide +kernel
#print axioms case2PortValue74_1_1

theorem case2PortKey74_1_1 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey74_1_1

theorem case2PortValue74_1_2 : case2RowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue74_1_2

theorem case2PortKey74_1_2 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey74_1_2

theorem case2PortValue74_1_3 : case2RowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case2RowKey) = case2BEntry166.1 from rfl, case2PortBLookup166]
  decide +kernel
#print axioms case2PortValue74_1_3

theorem case2PortKey74_1_3 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey74_1_3

theorem case2PortValue74_1_4 : case2RowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case2RowKey) = case2BEntry159.1 from rfl, case2PortBLookup159]
  decide +kernel
#print axioms case2PortValue74_1_4

theorem case2PortKey74_1_4 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey74_1_4

theorem case2PortValue74_1_5 : case2RowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case2RowKey) = case2BEntry163.1 from rfl, case2PortBLookup163]
  decide +kernel
#print axioms case2PortValue74_1_5

theorem case2PortKey74_1_5 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey74_1_5

theorem case2PortValues74Part1 : case2R74Part1.all case2RowOk = true := by
  simp only [case2R74Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue74_1_0, case2PortValue74_1_1, case2PortValue74_1_2, case2PortValue74_1_3, case2PortValue74_1_4, case2PortValue74_1_5]
#print axioms case2PortValues74Part1

theorem case2PortKeys74Part1 : case2R74Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R74Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey74_1_0, case2PortKey74_1_1, case2PortKey74_1_2, case2PortKey74_1_3, case2PortKey74_1_4, case2PortKey74_1_5, True.intro⟩
#print axioms case2PortKeys74Part1

theorem case2PortValues74 : case2R74.all case2RowOk = true := by
  simp only [case2R74, List.all_append, Bool.true_and, case2PortValues74Part0, case2PortValues74Part1]
#print axioms case2PortValues74

theorem case2PortKeys74 : case2R74.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R74, List.all_append, Bool.true_and, case2PortKeys74Part0, case2PortKeys74Part1]
#print axioms case2PortKeys74

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue75_0_0 : case2RowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue75_0_0

theorem case2PortKey75_0_0 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey75_0_0

theorem case2PortValue75_0_1 : case2RowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue75_0_1

theorem case2PortKey75_0_1 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey75_0_1

theorem case2PortValue75_0_2 : case2RowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue75_0_2

theorem case2PortKey75_0_2 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey75_0_2

theorem case2PortValue75_0_3 : case2RowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue75_0_3

theorem case2PortKey75_0_3 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey75_0_3

theorem case2PortValue75_0_4 : case2RowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue75_0_4

theorem case2PortKey75_0_4 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey75_0_4

theorem case2PortValue75_0_5 : case2RowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case2RowKey) = case2BEntry164.1 from rfl, case2PortBLookup164]
  decide +kernel
#print axioms case2PortValue75_0_5

theorem case2PortKey75_0_5 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey75_0_5

theorem case2PortValue75_0_6 : case2RowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case2RowKey) = case2BEntry169.1 from rfl, case2PortBLookup169]
  decide +kernel
#print axioms case2PortValue75_0_6

theorem case2PortKey75_0_6 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey75_0_6

theorem case2PortValue75_0_7 : case2RowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue75_0_7

theorem case2PortKey75_0_7 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey75_0_7

theorem case2PortValues75Part0 : case2R75Part0.all case2RowOk = true := by
  simp only [case2R75Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue75_0_0, case2PortValue75_0_1, case2PortValue75_0_2, case2PortValue75_0_3, case2PortValue75_0_4, case2PortValue75_0_5, case2PortValue75_0_6, case2PortValue75_0_7]
#print axioms case2PortValues75Part0

theorem case2PortKeys75Part0 : case2R75Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey75_0_0, case2PortKey75_0_1, case2PortKey75_0_2, case2PortKey75_0_3, case2PortKey75_0_4, case2PortKey75_0_5, case2PortKey75_0_6, case2PortKey75_0_7, True.intro⟩
#print axioms case2PortKeys75Part0

theorem case2PortValue75_1_0 : case2RowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue75_1_0

theorem case2PortKey75_1_0 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey75_1_0

theorem case2PortValue75_1_1 : case2RowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue75_1_1

theorem case2PortKey75_1_1 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey75_1_1

theorem case2PortValue75_1_2 : case2RowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case2RowKey) = case2BEntry165.1 from rfl, case2PortBLookup165]
  decide +kernel
#print axioms case2PortValue75_1_2

theorem case2PortKey75_1_2 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey75_1_2

theorem case2PortValue75_1_3 : case2RowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case2RowKey) = case2BEntry170.1 from rfl, case2PortBLookup170]
  decide +kernel
#print axioms case2PortValue75_1_3

theorem case2PortKey75_1_3 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey75_1_3

theorem case2PortValue75_1_4 : case2RowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue75_1_4

theorem case2PortKey75_1_4 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey75_1_4

theorem case2PortValue75_1_5 : case2RowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case2RowKey) = case2BEntry166.1 from rfl, case2PortBLookup166]
  decide +kernel
#print axioms case2PortValue75_1_5

theorem case2PortKey75_1_5 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey75_1_5

theorem case2PortValue75_1_6 : case2RowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case2RowKey) = case2BEntry171.1 from rfl, case2PortBLookup171]
  decide +kernel
#print axioms case2PortValue75_1_6

theorem case2PortKey75_1_6 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey75_1_6

theorem case2PortValue75_1_7 : case2RowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case2RowKey) = case2BEntry172.1 from rfl, case2PortBLookup172]
  decide +kernel
#print axioms case2PortValue75_1_7

theorem case2PortKey75_1_7 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey75_1_7

theorem case2PortValues75Part1 : case2R75Part1.all case2RowOk = true := by
  simp only [case2R75Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue75_1_0, case2PortValue75_1_1, case2PortValue75_1_2, case2PortValue75_1_3, case2PortValue75_1_4, case2PortValue75_1_5, case2PortValue75_1_6, case2PortValue75_1_7]
#print axioms case2PortValues75Part1

theorem case2PortKeys75Part1 : case2R75Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey75_1_0, case2PortKey75_1_1, case2PortKey75_1_2, case2PortKey75_1_3, case2PortKey75_1_4, case2PortKey75_1_5, case2PortKey75_1_6, case2PortKey75_1_7, True.intro⟩
#print axioms case2PortKeys75Part1

theorem case2PortValue75_2_0 : case2RowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue75_2_0

theorem case2PortKey75_2_0 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey75_2_0

theorem case2PortValue75_2_1 : case2RowOk ((75,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case2RowKey) = case2BEntry181.1 from rfl, case2PortBLookup181]
  decide +kernel
#print axioms case2PortValue75_2_1

theorem case2PortKey75_2_1 : decide (((75,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey75_2_1

theorem case2PortValue75_2_2 : case2RowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case2RowKey) = case2BEntry159.1 from rfl, case2PortBLookup159]
  decide +kernel
#print axioms case2PortValue75_2_2

theorem case2PortKey75_2_2 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey75_2_2

theorem case2PortValue75_2_3 : case2RowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case2RowKey) = case2BEntry163.1 from rfl, case2PortBLookup163]
  decide +kernel
#print axioms case2PortValue75_2_3

theorem case2PortKey75_2_3 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey75_2_3

theorem case2PortValue75_2_4 : case2RowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : Case2RowKey) = case2BEntry167.1 from rfl, case2PortBLookup167]
  decide +kernel
#print axioms case2PortValue75_2_4

theorem case2PortKey75_2_4 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey75_2_4

theorem case2PortValue75_2_5 : case2RowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : Case2RowKey) = case2BEntry168.1 from rfl, case2PortBLookup168]
  decide +kernel
#print axioms case2PortValue75_2_5

theorem case2PortKey75_2_5 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey75_2_5

theorem case2PortValues75Part2 : case2R75Part2.all case2RowOk = true := by
  simp only [case2R75Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue75_2_0, case2PortValue75_2_1, case2PortValue75_2_2, case2PortValue75_2_3, case2PortValue75_2_4, case2PortValue75_2_5]
#print axioms case2PortValues75Part2

theorem case2PortKeys75Part2 : case2R75Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey75_2_0, case2PortKey75_2_1, case2PortKey75_2_2, case2PortKey75_2_3, case2PortKey75_2_4, case2PortKey75_2_5, True.intro⟩
#print axioms case2PortKeys75Part2

theorem case2PortValues75 : case2R75.all case2RowOk = true := by
  simp only [case2R75, List.all_append, Bool.true_and, case2PortValues75Part0, case2PortValues75Part1, case2PortValues75Part2]
#print axioms case2PortValues75

theorem case2PortKeys75 : case2R75.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75, List.all_append, Bool.true_and, case2PortKeys75Part0, case2PortKeys75Part1, case2PortKeys75Part2]
#print axioms case2PortKeys75

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue76_0_0 : case2RowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue76_0_0

theorem case2PortKey76_0_0 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey76_0_0

theorem case2PortValue76_0_1 : case2RowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue76_0_1

theorem case2PortKey76_0_1 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey76_0_1

theorem case2PortValue76_0_2 : case2RowOk ((76,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue76_0_2

theorem case2PortKey76_0_2 : decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey76_0_2

theorem case2PortValue76_0_3 : case2RowOk ((76,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue76_0_3

theorem case2PortKey76_0_3 : decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey76_0_3

theorem case2PortValue76_0_4 : case2RowOk ((76,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue76_0_4

theorem case2PortKey76_0_4 : decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey76_0_4

theorem case2PortValue76_0_5 : case2RowOk ((76,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case2RowKey) = case2BEntry164.1 from rfl, case2PortBLookup164]
  decide +kernel
#print axioms case2PortValue76_0_5

theorem case2PortKey76_0_5 : decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey76_0_5

theorem case2PortValue76_0_6 : case2RowOk ((76,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case2RowKey) = case2BEntry169.1 from rfl, case2PortBLookup169]
  decide +kernel
#print axioms case2PortValue76_0_6

theorem case2PortKey76_0_6 : decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey76_0_6

theorem case2PortValue76_0_7 : case2RowOk ((76,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : Case2RowKey) = case2BEntry177.1 from rfl, case2PortBLookup177]
  decide +kernel
#print axioms case2PortValue76_0_7

theorem case2PortKey76_0_7 : decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem177)
#print axioms case2PortKey76_0_7

theorem case2PortValues76Part0 : case2R76Part0.all case2RowOk = true := by
  simp only [case2R76Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_0_0, case2PortValue76_0_1, case2PortValue76_0_2, case2PortValue76_0_3, case2PortValue76_0_4, case2PortValue76_0_5, case2PortValue76_0_6, case2PortValue76_0_7]
#print axioms case2PortValues76Part0

theorem case2PortKeys76Part0 : case2R76Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_0_0, case2PortKey76_0_1, case2PortKey76_0_2, case2PortKey76_0_3, case2PortKey76_0_4, case2PortKey76_0_5, case2PortKey76_0_6, case2PortKey76_0_7, True.intro⟩
#print axioms case2PortKeys76Part0

theorem case2PortValue76_1_0 : case2RowOk ((76,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue76_1_0

theorem case2PortKey76_1_0 : decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey76_1_0

theorem case2PortValue76_1_1 : case2RowOk ((76,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue76_1_1

theorem case2PortKey76_1_1 : decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey76_1_1

theorem case2PortValue76_1_2 : case2RowOk ((76,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue76_1_2

theorem case2PortKey76_1_2 : decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey76_1_2

theorem case2PortValue76_1_3 : case2RowOk ((76,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case2RowKey) = case2BEntry165.1 from rfl, case2PortBLookup165]
  decide +kernel
#print axioms case2PortValue76_1_3

theorem case2PortKey76_1_3 : decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey76_1_3

theorem case2PortValue76_1_4 : case2RowOk ((76,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case2RowKey) = case2BEntry170.1 from rfl, case2PortBLookup170]
  decide +kernel
#print axioms case2PortValue76_1_4

theorem case2PortKey76_1_4 : decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey76_1_4

theorem case2PortValue76_1_5 : case2RowOk ((76,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : Case2RowKey) = case2BEntry178.1 from rfl, case2PortBLookup178]
  decide +kernel
#print axioms case2PortValue76_1_5

theorem case2PortKey76_1_5 : decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem178)
#print axioms case2PortKey76_1_5

theorem case2PortValue76_1_6 : case2RowOk ((76,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue76_1_6

theorem case2PortKey76_1_6 : decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey76_1_6

theorem case2PortValue76_1_7 : case2RowOk ((76,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case2RowKey) = case2BEntry166.1 from rfl, case2PortBLookup166]
  decide +kernel
#print axioms case2PortValue76_1_7

theorem case2PortKey76_1_7 : decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey76_1_7

theorem case2PortValues76Part1 : case2R76Part1.all case2RowOk = true := by
  simp only [case2R76Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_1_0, case2PortValue76_1_1, case2PortValue76_1_2, case2PortValue76_1_3, case2PortValue76_1_4, case2PortValue76_1_5, case2PortValue76_1_6, case2PortValue76_1_7]
#print axioms case2PortValues76Part1

theorem case2PortKeys76Part1 : case2R76Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_1_0, case2PortKey76_1_1, case2PortKey76_1_2, case2PortKey76_1_3, case2PortKey76_1_4, case2PortKey76_1_5, case2PortKey76_1_6, case2PortKey76_1_7, True.intro⟩
#print axioms case2PortKeys76Part1

theorem case2PortValue76_2_0 : case2RowOk ((76,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case2RowKey) = case2BEntry171.1 from rfl, case2PortBLookup171]
  decide +kernel
#print axioms case2PortValue76_2_0

theorem case2PortKey76_2_0 : decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey76_2_0

theorem case2PortValue76_2_1 : case2RowOk ((76,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : Case2RowKey) = case2BEntry179.1 from rfl, case2PortBLookup179]
  decide +kernel
#print axioms case2PortValue76_2_1

theorem case2PortKey76_2_1 : decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem179)
#print axioms case2PortKey76_2_1

theorem case2PortValue76_2_2 : case2RowOk ((76,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case2RowKey) = case2BEntry172.1 from rfl, case2PortBLookup172]
  decide +kernel
#print axioms case2PortValue76_2_2

theorem case2PortKey76_2_2 : decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey76_2_2

theorem case2PortValue76_2_3 : case2RowOk ((76,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : Case2RowKey) = case2BEntry180.1 from rfl, case2PortBLookup180]
  decide +kernel
#print axioms case2PortValue76_2_3

theorem case2PortKey76_2_3 : decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem180)
#print axioms case2PortKey76_2_3

theorem case2PortValue76_2_4 : case2RowOk ((76,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue76_2_4

theorem case2PortKey76_2_4 : decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey76_2_4

theorem case2PortValue76_2_5 : case2RowOk ((76,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case2RowKey) = case2BEntry181.1 from rfl, case2PortBLookup181]
  decide +kernel
#print axioms case2PortValue76_2_5

theorem case2PortKey76_2_5 : decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey76_2_5

theorem case2PortValue76_2_6 : case2RowOk ((76,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : Case2RowKey) = case2BEntry182.1 from rfl, case2PortBLookup182]
  decide +kernel
#print axioms case2PortValue76_2_6

theorem case2PortKey76_2_6 : decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem182)
#print axioms case2PortKey76_2_6

theorem case2PortValue76_2_7 : case2RowOk ((76,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,0⟩ : Case2RowKey) = case2BEntry193.1 from rfl, case2PortBLookup193]
  decide +kernel
#print axioms case2PortValue76_2_7

theorem case2PortKey76_2_7 : decide (((76,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem193)
#print axioms case2PortKey76_2_7

theorem case2PortValues76Part2 : case2R76Part2.all case2RowOk = true := by
  simp only [case2R76Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_2_0, case2PortValue76_2_1, case2PortValue76_2_2, case2PortValue76_2_3, case2PortValue76_2_4, case2PortValue76_2_5, case2PortValue76_2_6, case2PortValue76_2_7]
#print axioms case2PortValues76Part2

theorem case2PortKeys76Part2 : case2R76Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_2_0, case2PortKey76_2_1, case2PortKey76_2_2, case2PortKey76_2_3, case2PortKey76_2_4, case2PortKey76_2_5, case2PortKey76_2_6, case2PortKey76_2_7, True.intro⟩
#print axioms case2PortKeys76Part2

theorem case2PortValue76_3_0 : case2RowOk ((76,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : Case2RowKey) = case2BEntry183.1 from rfl, case2PortBLookup183]
  decide +kernel
#print axioms case2PortValue76_3_0

theorem case2PortKey76_3_0 : decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem183)
#print axioms case2PortKey76_3_0

theorem case2PortValue76_3_1 : case2RowOk ((76,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,1⟩ : Case2RowKey) = case2BEntry195.1 from rfl, case2PortBLookup195]
  decide +kernel
#print axioms case2PortValue76_3_1

theorem case2PortKey76_3_1 : decide (((76,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem195)
#print axioms case2PortKey76_3_1

theorem case2PortValue76_3_2 : case2RowOk ((76,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case2RowKey) = case2BEntry159.1 from rfl, case2PortBLookup159]
  decide +kernel
#print axioms case2PortValue76_3_2

theorem case2PortKey76_3_2 : decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey76_3_2

theorem case2PortValue76_3_3 : case2RowOk ((76,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case2RowKey) = case2BEntry163.1 from rfl, case2PortBLookup163]
  decide +kernel
#print axioms case2PortValue76_3_3

theorem case2PortKey76_3_3 : decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey76_3_3

theorem case2PortValue76_3_4 : case2RowOk ((76,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : Case2RowKey) = case2BEntry167.1 from rfl, case2PortBLookup167]
  decide +kernel
#print axioms case2PortValue76_3_4

theorem case2PortKey76_3_4 : decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey76_3_4

theorem case2PortValue76_3_5 : case2RowOk ((76,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : Case2RowKey) = case2BEntry174.1 from rfl, case2PortBLookup174]
  decide +kernel
#print axioms case2PortValue76_3_5

theorem case2PortKey76_3_5 : decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem174)
#print axioms case2PortKey76_3_5

theorem case2PortValue76_3_6 : case2RowOk ((76,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : Case2RowKey) = case2BEntry168.1 from rfl, case2PortBLookup168]
  decide +kernel
#print axioms case2PortValue76_3_6

theorem case2PortKey76_3_6 : decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey76_3_6

theorem case2PortValue76_3_7 : case2RowOk ((76,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : Case2RowKey) = case2BEntry175.1 from rfl, case2PortBLookup175]
  decide +kernel
#print axioms case2PortValue76_3_7

theorem case2PortKey76_3_7 : decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem175)
#print axioms case2PortKey76_3_7

theorem case2PortValues76Part3 : case2R76Part3.all case2RowOk = true := by
  simp only [case2R76Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_3_0, case2PortValue76_3_1, case2PortValue76_3_2, case2PortValue76_3_3, case2PortValue76_3_4, case2PortValue76_3_5, case2PortValue76_3_6, case2PortValue76_3_7]
#print axioms case2PortValues76Part3

theorem case2PortKeys76Part3 : case2R76Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_3_0, case2PortKey76_3_1, case2PortKey76_3_2, case2PortKey76_3_3, case2PortKey76_3_4, case2PortKey76_3_5, case2PortKey76_3_6, case2PortKey76_3_7, True.intro⟩
#print axioms case2PortKeys76Part3

theorem case2PortValues76 : case2R76.all case2RowOk = true := by
  simp only [case2R76, List.all_append, Bool.true_and, case2PortValues76Part0, case2PortValues76Part1, case2PortValues76Part2, case2PortValues76Part3]
#print axioms case2PortValues76

theorem case2PortKeys76 : case2R76.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76, List.all_append, Bool.true_and, case2PortKeys76Part0, case2PortKeys76Part1, case2PortKeys76Part2, case2PortKeys76Part3]
#print axioms case2PortKeys76

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue77_0_0 : case2RowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue77_0_0

theorem case2PortKey77_0_0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey77_0_0

theorem case2PortValue77_0_1 : case2RowOk ((77,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue77_0_1

theorem case2PortKey77_0_1 : decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey77_0_1

theorem case2PortValue77_0_2 : case2RowOk ((77,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue77_0_2

theorem case2PortKey77_0_2 : decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey77_0_2

theorem case2PortValue77_0_3 : case2RowOk ((77,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue77_0_3

theorem case2PortKey77_0_3 : decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey77_0_3

theorem case2PortValue77_0_4 : case2RowOk ((77,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue77_0_4

theorem case2PortKey77_0_4 : decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey77_0_4

theorem case2PortValue77_0_5 : case2RowOk ((77,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry107.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup107]
  decide +kernel
#print axioms case2PortValue77_0_5

theorem case2PortKey77_0_5 : decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey77_0_5

theorem case2PortValue77_0_6 : case2RowOk ((77,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry108.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup108]
  decide +kernel
#print axioms case2PortValue77_0_6

theorem case2PortKey77_0_6 : decide (((77,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey77_0_6

theorem case2PortValue77_0_7 : case2RowOk ((77,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue77_0_7

theorem case2PortKey77_0_7 : decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey77_0_7

theorem case2PortValues77Part0 : case2R77Part0.all case2RowOk = true := by
  simp only [case2R77Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue77_0_0, case2PortValue77_0_1, case2PortValue77_0_2, case2PortValue77_0_3, case2PortValue77_0_4, case2PortValue77_0_5, case2PortValue77_0_6, case2PortValue77_0_7]
#print axioms case2PortValues77Part0

theorem case2PortKeys77Part0 : case2R77Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey77_0_0, case2PortKey77_0_1, case2PortKey77_0_2, case2PortKey77_0_3, case2PortKey77_0_4, case2PortKey77_0_5, case2PortKey77_0_6, case2PortKey77_0_7, True.intro⟩
#print axioms case2PortKeys77Part0

theorem case2PortValue77_1_0 : case2RowOk ((77,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue77_1_0

theorem case2PortKey77_1_0 : decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey77_1_0

theorem case2PortValue77_1_1 : case2RowOk ((77,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue77_1_1

theorem case2PortKey77_1_1 : decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey77_1_1

theorem case2PortValue77_1_2 : case2RowOk ((77,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry114.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup114]
  decide +kernel
#print axioms case2PortValue77_1_2

theorem case2PortKey77_1_2 : decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey77_1_2

theorem case2PortValue77_1_3 : case2RowOk ((77,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry115.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup115]
  decide +kernel
#print axioms case2PortValue77_1_3

theorem case2PortKey77_1_3 : decide (((77,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey77_1_3

theorem case2PortValue77_1_4 : case2RowOk ((77,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue77_1_4

theorem case2PortKey77_1_4 : decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey77_1_4

theorem case2PortValue77_1_5 : case2RowOk ((77,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry119.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup119]
  decide +kernel
#print axioms case2PortValue77_1_5

theorem case2PortKey77_1_5 : decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey77_1_5

theorem case2PortValue77_1_6 : case2RowOk ((77,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry120.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup120]
  decide +kernel
#print axioms case2PortValue77_1_6

theorem case2PortKey77_1_6 : decide (((77,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey77_1_6

theorem case2PortValue77_1_7 : case2RowOk ((77,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry123.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup123]
  decide +kernel
#print axioms case2PortValue77_1_7

theorem case2PortKey77_1_7 : decide (((77,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey77_1_7

theorem case2PortValues77Part1 : case2R77Part1.all case2RowOk = true := by
  simp only [case2R77Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue77_1_0, case2PortValue77_1_1, case2PortValue77_1_2, case2PortValue77_1_3, case2PortValue77_1_4, case2PortValue77_1_5, case2PortValue77_1_6, case2PortValue77_1_7]
#print axioms case2PortValues77Part1

theorem case2PortKeys77Part1 : case2R77Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey77_1_0, case2PortKey77_1_1, case2PortKey77_1_2, case2PortKey77_1_3, case2PortKey77_1_4, case2PortKey77_1_5, case2PortKey77_1_6, case2PortKey77_1_7, True.intro⟩
#print axioms case2PortKeys77Part1

theorem case2PortValue77_2_0 : case2RowOk ((77,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry127.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup127]
  decide +kernel
#print axioms case2PortValue77_2_0

theorem case2PortKey77_2_0 : decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey77_2_0

theorem case2PortValue77_2_1 : case2RowOk ((77,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry128.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup128]
  decide +kernel
#print axioms case2PortValue77_2_1

theorem case2PortKey77_2_1 : decide (((77,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey77_2_1

theorem case2PortValue77_2_2 : case2RowOk ((77,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry129.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup129]
  decide +kernel
#print axioms case2PortValue77_2_2

theorem case2PortKey77_2_2 : decide (((77,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem129)
#print axioms case2PortKey77_2_2

theorem case2PortValue77_2_3 : case2RowOk ((77,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry132.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup132]
  decide +kernel
#print axioms case2PortValue77_2_3

theorem case2PortKey77_2_3 : decide (((77,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem132)
#print axioms case2PortKey77_2_3

theorem case2PortValue77_2_4 : case2RowOk ((77,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry137.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup137]
  decide +kernel
#print axioms case2PortValue77_2_4

theorem case2PortKey77_2_4 : decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey77_2_4

theorem case2PortValue77_2_5 : case2RowOk ((77,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry138.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup138]
  decide +kernel
#print axioms case2PortValue77_2_5

theorem case2PortKey77_2_5 : decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey77_2_5

theorem case2PortValue77_2_6 : case2RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 77) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue77_2_6

theorem case2PortKey77_2_6 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey77_2_6

theorem case2PortValues77Part2 : case2R77Part2.all case2RowOk = true := by
  simp only [case2R77Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue77_2_0, case2PortValue77_2_1, case2PortValue77_2_2, case2PortValue77_2_3, case2PortValue77_2_4, case2PortValue77_2_5, case2PortValue77_2_6]
#print axioms case2PortValues77Part2

theorem case2PortKeys77Part2 : case2R77Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey77_2_0, case2PortKey77_2_1, case2PortKey77_2_2, case2PortKey77_2_3, case2PortKey77_2_4, case2PortKey77_2_5, case2PortKey77_2_6, True.intro⟩
#print axioms case2PortKeys77Part2

theorem case2PortValues77 : case2R77.all case2RowOk = true := by
  simp only [case2R77, List.all_append, Bool.true_and, case2PortValues77Part0, case2PortValues77Part1, case2PortValues77Part2]
#print axioms case2PortValues77

theorem case2PortKeys77 : case2R77.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77, List.all_append, Bool.true_and, case2PortKeys77Part0, case2PortKeys77Part1, case2PortKeys77Part2]
#print axioms case2PortKeys77

end Conjectures.Erdos.P931.FourThree
