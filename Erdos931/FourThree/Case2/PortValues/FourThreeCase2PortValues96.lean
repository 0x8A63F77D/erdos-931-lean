module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue96_0_0 : case2RowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 96) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue96_0_0

theorem case2PortKey96_0_0 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey96_0_0

theorem case2PortValue96_0_1 : case2RowOk ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 96) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue96_0_1

theorem case2PortKey96_0_1 : decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey96_0_1

theorem case2PortValue96_0_2 : case2RowOk ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 96) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue96_0_2

theorem case2PortKey96_0_2 : decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey96_0_2

theorem case2PortValue96_0_3 : case2RowOk ((96,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry157.1)
    (case2LookupBlock case2BlockCache 96) = 0) = true
  rw [case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue96_0_3

theorem case2PortKey96_0_3 : decide (((96,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey96_0_3

theorem case2PortValue96_0_4 : case2RowOk ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 96) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue96_0_4

theorem case2PortKey96_0_4 : decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey96_0_4

theorem case2PortValue96_0_5 : case2RowOk ((96,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry158.1)
    (case2LookupBlock case2BlockCache 96) = 0) = true
  rw [case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue96_0_5

theorem case2PortKey96_0_5 : decide (((96,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey96_0_5

theorem case2PortValues96Part0 : case2R96Part0.all case2RowOk = true := by
  simp only [case2R96Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue96_0_0, case2PortValue96_0_1, case2PortValue96_0_2, case2PortValue96_0_3, case2PortValue96_0_4, case2PortValue96_0_5]
#print axioms case2PortValues96Part0

theorem case2PortKeys96Part0 : case2R96Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R96Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey96_0_0, case2PortKey96_0_1, case2PortKey96_0_2, case2PortKey96_0_3, case2PortKey96_0_4, case2PortKey96_0_5, True.intro⟩
#print axioms case2PortKeys96Part0

theorem case2PortValues96 : case2R96.all case2RowOk = true := case2PortValues96Part0
#print axioms case2PortValues96

theorem case2PortKeys96 : case2R96.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys96Part0
#print axioms case2PortKeys96

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue97_0_0 : case2RowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue97_0_0

theorem case2PortKey97_0_0 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey97_0_0

theorem case2PortValue97_0_1 : case2RowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue97_0_1

theorem case2PortKey97_0_1 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey97_0_1

theorem case2PortValue97_0_2 : case2RowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue97_0_2

theorem case2PortKey97_0_2 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey97_0_2

theorem case2PortValue97_0_3 : case2RowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue97_0_3

theorem case2PortKey97_0_3 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey97_0_3

theorem case2PortValue97_0_4 : case2RowOk ((97,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue97_0_4

theorem case2PortKey97_0_4 : decide (((97,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey97_0_4

theorem case2PortValue97_0_5 : case2RowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue97_0_5

theorem case2PortKey97_0_5 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey97_0_5

theorem case2PortValue97_0_6 : case2RowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue97_0_6

theorem case2PortKey97_0_6 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey97_0_6

theorem case2PortValue97_0_7 : case2RowOk ((97,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue97_0_7

theorem case2PortKey97_0_7 : decide (((97,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey97_0_7

theorem case2PortValues97Part0 : case2R97Part0.all case2RowOk = true := by
  simp only [case2R97Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue97_0_0, case2PortValue97_0_1, case2PortValue97_0_2, case2PortValue97_0_3, case2PortValue97_0_4, case2PortValue97_0_5, case2PortValue97_0_6, case2PortValue97_0_7]
#print axioms case2PortValues97Part0

theorem case2PortKeys97Part0 : case2R97Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R97Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey97_0_0, case2PortKey97_0_1, case2PortKey97_0_2, case2PortKey97_0_3, case2PortKey97_0_4, case2PortKey97_0_5, case2PortKey97_0_6, case2PortKey97_0_7, True.intro⟩
#print axioms case2PortKeys97Part0

theorem case2PortValue97_1_0 : case2RowOk ((97,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue97_1_0

theorem case2PortKey97_1_0 : decide (((97,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey97_1_0

theorem case2PortValue97_1_1 : case2RowOk ((97,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case2RowKey) = case2BEntry173.1 from rfl, case2PortBLookup173]
  decide +kernel
#print axioms case2PortValue97_1_1

theorem case2PortKey97_1_1 : decide (((97,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey97_1_1

theorem case2PortValues97Part1 : case2R97Part1.all case2RowOk = true := by
  simp only [case2R97Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue97_1_0, case2PortValue97_1_1]
#print axioms case2PortValues97Part1

theorem case2PortKeys97Part1 : case2R97Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R97Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey97_1_0, case2PortKey97_1_1, True.intro⟩
#print axioms case2PortKeys97Part1

theorem case2PortValues97 : case2R97.all case2RowOk = true := by
  simp only [case2R97, List.all_append, Bool.true_and, case2PortValues97Part0, case2PortValues97Part1]
#print axioms case2PortValues97

theorem case2PortKeys97 : case2R97.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R97, List.all_append, Bool.true_and, case2PortKeys97Part0, case2PortKeys97Part1]
#print axioms case2PortKeys97

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue98_0_0 : case2RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue98_0_0

theorem case2PortKey98_0_0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey98_0_0

theorem case2PortValue98_0_1 : case2RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue98_0_1

theorem case2PortKey98_0_1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey98_0_1

theorem case2PortValue98_0_2 : case2RowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue98_0_2

theorem case2PortKey98_0_2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey98_0_2

theorem case2PortValue98_0_3 : case2RowOk ((98,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue98_0_3

theorem case2PortKey98_0_3 : decide (((98,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey98_0_3

theorem case2PortValue98_0_4 : case2RowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue98_0_4

theorem case2PortKey98_0_4 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey98_0_4

theorem case2PortValue98_0_5 : case2RowOk ((98,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 98) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue98_0_5

theorem case2PortKey98_0_5 : decide (((98,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey98_0_5

theorem case2PortValues98Part0 : case2R98Part0.all case2RowOk = true := by
  simp only [case2R98Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue98_0_0, case2PortValue98_0_1, case2PortValue98_0_2, case2PortValue98_0_3, case2PortValue98_0_4, case2PortValue98_0_5]
#print axioms case2PortValues98Part0

theorem case2PortKeys98Part0 : case2R98Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R98Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey98_0_0, case2PortKey98_0_1, case2PortKey98_0_2, case2PortKey98_0_3, case2PortKey98_0_4, case2PortKey98_0_5, True.intro⟩
#print axioms case2PortKeys98Part0

theorem case2PortValues98 : case2R98.all case2RowOk = true := case2PortValues98Part0
#print axioms case2PortValues98

theorem case2PortKeys98 : case2R98.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys98Part0
#print axioms case2PortKeys98

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue99_0_0 : case2RowOk ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 99) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue99_0_0

theorem case2PortKey99_0_0 : decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey99_0_0

theorem case2PortValue99_0_1 : case2RowOk ((99,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 99) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue99_0_1

theorem case2PortKey99_0_1 : decide (((99,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey99_0_1

theorem case2PortValues99Part0 : case2R99Part0.all case2RowOk = true := by
  simp only [case2R99Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue99_0_0, case2PortValue99_0_1]
#print axioms case2PortValues99Part0

theorem case2PortKeys99Part0 : case2R99Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R99Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey99_0_0, case2PortKey99_0_1, True.intro⟩
#print axioms case2PortKeys99Part0

theorem case2PortValues99 : case2R99.all case2RowOk = true := case2PortValues99Part0
#print axioms case2PortValues99

theorem case2PortKeys99 : case2R99.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys99Part0
#print axioms case2PortKeys99

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues100 : case2R100.all case2RowOk = true := rfl
#print axioms case2PortValues100

theorem case2PortKeys100 : case2R100.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys100

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue101_0_0 : case2RowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 101) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue101_0_0

theorem case2PortKey101_0_0 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey101_0_0

theorem case2PortValues101Part0 : case2R101Part0.all case2RowOk = true := by
  simp only [case2R101Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue101_0_0]
#print axioms case2PortValues101Part0

theorem case2PortKeys101Part0 : case2R101Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R101Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey101_0_0, True.intro⟩
#print axioms case2PortKeys101Part0

theorem case2PortValues101 : case2R101.all case2RowOk = true := case2PortValues101Part0
#print axioms case2PortValues101

theorem case2PortKeys101 : case2R101.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys101Part0
#print axioms case2PortKeys101

end Conjectures.Erdos.P931.FourThree
