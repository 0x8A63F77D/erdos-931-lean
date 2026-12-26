module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue78_0_0 : case2RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue78_0_0

theorem case2PortKey78_0_0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey78_0_0

theorem case2PortValue78_0_1 : case2RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue78_0_1

theorem case2PortKey78_0_1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey78_0_1

theorem case2PortValue78_0_2 : case2RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue78_0_2

theorem case2PortKey78_0_2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey78_0_2

theorem case2PortValue78_0_3 : case2RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue78_0_3

theorem case2PortKey78_0_3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey78_0_3

theorem case2PortValue78_0_4 : case2RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue78_0_4

theorem case2PortKey78_0_4 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey78_0_4

theorem case2PortValue78_0_5 : case2RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue78_0_5

theorem case2PortKey78_0_5 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey78_0_5

theorem case2PortValue78_0_6 : case2RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue78_0_6

theorem case2PortKey78_0_6 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey78_0_6

theorem case2PortValue78_0_7 : case2RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue78_0_7

theorem case2PortKey78_0_7 : decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey78_0_7

theorem case2PortValues78Part0 : case2R78Part0.all case2RowOk = true := by
  simp only [case2R78Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue78_0_0, case2PortValue78_0_1, case2PortValue78_0_2, case2PortValue78_0_3, case2PortValue78_0_4, case2PortValue78_0_5, case2PortValue78_0_6, case2PortValue78_0_7]
#print axioms case2PortValues78Part0

theorem case2PortKeys78Part0 : case2R78Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R78Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey78_0_0, case2PortKey78_0_1, case2PortKey78_0_2, case2PortKey78_0_3, case2PortKey78_0_4, case2PortKey78_0_5, case2PortKey78_0_6, case2PortKey78_0_7, True.intro⟩
#print axioms case2PortKeys78Part0

theorem case2PortValue78_1_0 : case2RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue78_1_0

theorem case2PortKey78_1_0 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey78_1_0

theorem case2PortValue78_1_1 : case2RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue78_1_1

theorem case2PortKey78_1_1 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey78_1_1

theorem case2PortValue78_1_2 : case2RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 78) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue78_1_2

theorem case2PortKey78_1_2 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey78_1_2

theorem case2PortValues78Part1 : case2R78Part1.all case2RowOk = true := by
  simp only [case2R78Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue78_1_0, case2PortValue78_1_1, case2PortValue78_1_2]
#print axioms case2PortValues78Part1

theorem case2PortKeys78Part1 : case2R78Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R78Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey78_1_0, case2PortKey78_1_1, case2PortKey78_1_2, True.intro⟩
#print axioms case2PortKeys78Part1

theorem case2PortValues78 : case2R78.all case2RowOk = true := by
  simp only [case2R78, List.all_append, Bool.true_and, case2PortValues78Part0, case2PortValues78Part1]
#print axioms case2PortValues78

theorem case2PortKeys78 : case2R78.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R78, List.all_append, Bool.true_and, case2PortKeys78Part0, case2PortKeys78Part1]
#print axioms case2PortKeys78

end Conjectures.Erdos.P931.FourThree
