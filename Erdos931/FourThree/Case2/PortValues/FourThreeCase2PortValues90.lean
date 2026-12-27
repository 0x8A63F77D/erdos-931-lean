module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue90_0_0 : case2RowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue90_0_0

theorem case2PortKey90_0_0 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey90_0_0

theorem case2PortValue90_0_1 : case2RowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue90_0_1

theorem case2PortKey90_0_1 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey90_0_1

theorem case2PortValue90_0_2 : case2RowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue90_0_2

theorem case2PortKey90_0_2 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey90_0_2

theorem case2PortValue90_0_3 : case2RowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue90_0_3

theorem case2PortKey90_0_3 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey90_0_3

theorem case2PortValue90_0_4 : case2RowOk ((90,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue90_0_4

theorem case2PortKey90_0_4 : decide (((90,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey90_0_4

theorem case2PortValue90_0_5 : case2RowOk ((90,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case2RowKey) = case2BEntry164.1 from rfl, case2PortBLookup164]
  decide +kernel
#print axioms case2PortValue90_0_5

theorem case2PortKey90_0_5 : decide (((90,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey90_0_5

theorem case2PortValue90_0_6 : case2RowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue90_0_6

theorem case2PortKey90_0_6 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey90_0_6

theorem case2PortValue90_0_7 : case2RowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue90_0_7

theorem case2PortKey90_0_7 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey90_0_7

theorem case2PortValues90Part0 : case2R90Part0.all case2RowOk = true := by
  simp only [case2R90Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue90_0_0, case2PortValue90_0_1, case2PortValue90_0_2, case2PortValue90_0_3, case2PortValue90_0_4, case2PortValue90_0_5, case2PortValue90_0_6, case2PortValue90_0_7]
#print axioms case2PortValues90Part0

theorem case2PortKeys90Part0 : case2R90Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R90Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey90_0_0, case2PortKey90_0_1, case2PortKey90_0_2, case2PortKey90_0_3, case2PortKey90_0_4, case2PortKey90_0_5, case2PortKey90_0_6, case2PortKey90_0_7, True.intro⟩
#print axioms case2PortKeys90Part0

theorem case2PortValue90_1_0 : case2RowOk ((90,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue90_1_0

theorem case2PortKey90_1_0 : decide (((90,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey90_1_0

theorem case2PortValue90_1_1 : case2RowOk ((90,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case2RowKey) = case2BEntry165.1 from rfl, case2PortBLookup165]
  decide +kernel
#print axioms case2PortValue90_1_1

theorem case2PortKey90_1_1 : decide (((90,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey90_1_1

theorem case2PortValue90_1_2 : case2RowOk ((90,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue90_1_2

theorem case2PortKey90_1_2 : decide (((90,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey90_1_2

theorem case2PortValue90_1_3 : case2RowOk ((90,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case2RowKey) = case2BEntry166.1 from rfl, case2PortBLookup166]
  decide +kernel
#print axioms case2PortValue90_1_3

theorem case2PortKey90_1_3 : decide (((90,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey90_1_3

theorem case2PortValue90_1_4 : case2RowOk ((90,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue90_1_4

theorem case2PortKey90_1_4 : decide (((90,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey90_1_4

theorem case2PortValue90_1_5 : case2RowOk ((90,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case2RowKey) = case2BEntry181.1 from rfl, case2PortBLookup181]
  decide +kernel
#print axioms case2PortValue90_1_5

theorem case2PortKey90_1_5 : decide (((90,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey90_1_5

theorem case2PortValues90Part1 : case2R90Part1.all case2RowOk = true := by
  simp only [case2R90Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue90_1_0, case2PortValue90_1_1, case2PortValue90_1_2, case2PortValue90_1_3, case2PortValue90_1_4, case2PortValue90_1_5]
#print axioms case2PortValues90Part1

theorem case2PortKeys90Part1 : case2R90Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R90Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey90_1_0, case2PortKey90_1_1, case2PortKey90_1_2, case2PortKey90_1_3, case2PortKey90_1_4, case2PortKey90_1_5, True.intro⟩
#print axioms case2PortKeys90Part1

theorem case2PortValues90 : case2R90.all case2RowOk = true := by
  simp only [case2R90, List.all_append, Bool.true_and, case2PortValues90Part0, case2PortValues90Part1]
#print axioms case2PortValues90

theorem case2PortKeys90 : case2R90.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R90, List.all_append, Bool.true_and, case2PortKeys90Part0, case2PortKeys90Part1]
#print axioms case2PortKeys90

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue91_0_0 : case2RowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue91_0_0

theorem case2PortKey91_0_0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey91_0_0

theorem case2PortValue91_0_1 : case2RowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue91_0_1

theorem case2PortKey91_0_1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey91_0_1

theorem case2PortValue91_0_2 : case2RowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue91_0_2

theorem case2PortKey91_0_2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey91_0_2

theorem case2PortValue91_0_3 : case2RowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue91_0_3

theorem case2PortKey91_0_3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey91_0_3

theorem case2PortValue91_0_4 : case2RowOk ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue91_0_4

theorem case2PortKey91_0_4 : decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey91_0_4

theorem case2PortValue91_0_5 : case2RowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue91_0_5

theorem case2PortKey91_0_5 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey91_0_5

theorem case2PortValue91_0_6 : case2RowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue91_0_6

theorem case2PortKey91_0_6 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey91_0_6

theorem case2PortValue91_0_7 : case2RowOk ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue91_0_7

theorem case2PortKey91_0_7 : decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey91_0_7

theorem case2PortValues91Part0 : case2R91Part0.all case2RowOk = true := by
  simp only [case2R91Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue91_0_0, case2PortValue91_0_1, case2PortValue91_0_2, case2PortValue91_0_3, case2PortValue91_0_4, case2PortValue91_0_5, case2PortValue91_0_6, case2PortValue91_0_7]
#print axioms case2PortValues91Part0

theorem case2PortKeys91Part0 : case2R91Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R91Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey91_0_0, case2PortKey91_0_1, case2PortKey91_0_2, case2PortKey91_0_3, case2PortKey91_0_4, case2PortKey91_0_5, case2PortKey91_0_6, case2PortKey91_0_7, True.intro⟩
#print axioms case2PortKeys91Part0

theorem case2PortValue91_1_0 : case2RowOk ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue91_1_0

theorem case2PortKey91_1_0 : decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey91_1_0

theorem case2PortValue91_1_1 : case2RowOk ((91,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry127.1)
    (case2LookupBlock case2BlockCache 91) = 0) = true
  rw [case2PortBLookup127]
  decide +kernel
#print axioms case2PortValue91_1_1

theorem case2PortKey91_1_1 : decide (((91,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey91_1_1

theorem case2PortValues91Part1 : case2R91Part1.all case2RowOk = true := by
  simp only [case2R91Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue91_1_0, case2PortValue91_1_1]
#print axioms case2PortValues91Part1

theorem case2PortKeys91Part1 : case2R91Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R91Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey91_1_0, case2PortKey91_1_1, True.intro⟩
#print axioms case2PortKeys91Part1

theorem case2PortValues91 : case2R91.all case2RowOk = true := by
  simp only [case2R91, List.all_append, Bool.true_and, case2PortValues91Part0, case2PortValues91Part1]
#print axioms case2PortValues91

theorem case2PortKeys91 : case2R91.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R91, List.all_append, Bool.true_and, case2PortKeys91Part0, case2PortKeys91Part1]
#print axioms case2PortKeys91

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue92_0_0 : case2RowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 92) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue92_0_0

theorem case2PortKey92_0_0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey92_0_0

theorem case2PortValue92_0_1 : case2RowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 92) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue92_0_1

theorem case2PortKey92_0_1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey92_0_1

theorem case2PortValue92_0_2 : case2RowOk ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 92) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue92_0_2

theorem case2PortKey92_0_2 : decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey92_0_2

theorem case2PortValue92_0_3 : case2RowOk ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 92) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue92_0_3

theorem case2PortKey92_0_3 : decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey92_0_3

theorem case2PortValues92Part0 : case2R92Part0.all case2RowOk = true := by
  simp only [case2R92Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue92_0_0, case2PortValue92_0_1, case2PortValue92_0_2, case2PortValue92_0_3]
#print axioms case2PortValues92Part0

theorem case2PortKeys92Part0 : case2R92Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R92Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey92_0_0, case2PortKey92_0_1, case2PortKey92_0_2, case2PortKey92_0_3, True.intro⟩
#print axioms case2PortKeys92Part0

theorem case2PortValues92 : case2R92.all case2RowOk = true := case2PortValues92Part0
#print axioms case2PortValues92

theorem case2PortKeys92 : case2R92.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys92Part0
#print axioms case2PortKeys92

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue93_0_0 : case2RowOk ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 93) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue93_0_0

theorem case2PortKey93_0_0 : decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey93_0_0

theorem case2PortValue93_0_1 : case2RowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 93) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue93_0_1

theorem case2PortKey93_0_1 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey93_0_1

theorem case2PortValues93Part0 : case2R93Part0.all case2RowOk = true := by
  simp only [case2R93Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue93_0_0, case2PortValue93_0_1]
#print axioms case2PortValues93Part0

theorem case2PortKeys93Part0 : case2R93Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R93Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey93_0_0, case2PortKey93_0_1, True.intro⟩
#print axioms case2PortKeys93Part0

theorem case2PortValues93 : case2R93.all case2RowOk = true := case2PortValues93Part0
#print axioms case2PortValues93

theorem case2PortKeys93 : case2R93.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys93Part0
#print axioms case2PortKeys93

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue94_0_0 : case2RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 94) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue94_0_0

theorem case2PortKey94_0_0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey94_0_0

theorem case2PortValue94_0_1 : case2RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 94) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue94_0_1

theorem case2PortKey94_0_1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey94_0_1

theorem case2PortValues94Part0 : case2R94Part0.all case2RowOk = true := by
  simp only [case2R94Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue94_0_0, case2PortValue94_0_1]
#print axioms case2PortValues94Part0

theorem case2PortKeys94Part0 : case2R94Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R94Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey94_0_0, case2PortKey94_0_1, True.intro⟩
#print axioms case2PortKeys94Part0

theorem case2PortValues94 : case2R94.all case2RowOk = true := case2PortValues94Part0
#print axioms case2PortValues94

theorem case2PortKeys94 : case2R94.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys94Part0
#print axioms case2PortKeys94

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue95_0_0 : case2RowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 95) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue95_0_0

theorem case2PortKey95_0_0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey95_0_0

theorem case2PortValue95_0_1 : case2RowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 95) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue95_0_1

theorem case2PortKey95_0_1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey95_0_1

theorem case2PortValue95_0_2 : case2RowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 95) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue95_0_2

theorem case2PortKey95_0_2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey95_0_2

theorem case2PortValue95_0_3 : case2RowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 95) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue95_0_3

theorem case2PortKey95_0_3 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey95_0_3

theorem case2PortValues95Part0 : case2R95Part0.all case2RowOk = true := by
  simp only [case2R95Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue95_0_0, case2PortValue95_0_1, case2PortValue95_0_2, case2PortValue95_0_3]
#print axioms case2PortValues95Part0

theorem case2PortKeys95Part0 : case2R95Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R95Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey95_0_0, case2PortKey95_0_1, case2PortKey95_0_2, case2PortKey95_0_3, True.intro⟩
#print axioms case2PortKeys95Part0

theorem case2PortValues95 : case2R95.all case2RowOk = true := case2PortValues95Part0
#print axioms case2PortValues95

theorem case2PortKeys95 : case2R95.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys95Part0
#print axioms case2PortKeys95

end Conjectures.Erdos.P931.FourThree
