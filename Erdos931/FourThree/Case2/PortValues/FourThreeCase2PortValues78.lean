module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue78_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry111.2)) && ((sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry112.2) && (sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry113.2)))) = true := by decide +kernel

theorem case2PortValue78_0_0 : case2RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).1).1).1))
#print axioms case2PortValue78_0_0

theorem case2PortKey78_0_0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey78_0_0

theorem case2PortValue78_0_1 : case2RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).1).1).2))
#print axioms case2PortValue78_0_1

theorem case2PortKey78_0_1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey78_0_1

theorem case2PortValue78_0_2 : case2RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).1).2).1))
#print axioms case2PortValue78_0_2

theorem case2PortKey78_0_2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey78_0_2

theorem case2PortValue78_0_3 : case2RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).1).2).2))
#print axioms case2PortValue78_0_3

theorem case2PortKey78_0_3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey78_0_3

theorem case2PortValue78_0_4 : case2RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).2).1).1))
#print axioms case2PortValue78_0_4

theorem case2PortKey78_0_4 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey78_0_4

theorem case2PortValue78_0_5 : case2RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).2).1).2))
#print axioms case2PortValue78_0_5

theorem case2PortKey78_0_5 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey78_0_5

theorem case2PortValue78_0_6 : case2RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).2).2).1))
#print axioms case2PortValue78_0_6

theorem case2PortKey78_0_6 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey78_0_6

theorem case2PortValue78_0_7 : case2RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue78_0_0_batch).2).2).2))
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

private theorem case2PortValue78_1_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry118.2) && ((sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 78) case2BEntry154.2))) = true := by decide +kernel

theorem case2PortValue78_1_0 : case2RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue78_1_0_batch).1))
#print axioms case2PortValue78_1_0

theorem case2PortKey78_1_0 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey78_1_0

theorem case2PortValue78_1_1 : case2RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue78_1_0_batch).2).1))
#print axioms case2PortValue78_1_1

theorem case2PortKey78_1_1 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey78_1_1

theorem case2PortValue78_1_2 : case2RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 78 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue78_1_0_batch).2).2))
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

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue79_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry111.2))) && (((sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 79) case2BEntry156.2)))) = true := by decide +kernel

theorem case2PortValue79_0_0 : case2RowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).1).1).1))
#print axioms case2PortValue79_0_0

theorem case2PortKey79_0_0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey79_0_0

theorem case2PortValue79_0_1 : case2RowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).1).1).2))
#print axioms case2PortValue79_0_1

theorem case2PortKey79_0_1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey79_0_1

theorem case2PortValue79_0_2 : case2RowOk ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).1).2).1))
#print axioms case2PortValue79_0_2

theorem case2PortKey79_0_2 : decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey79_0_2

theorem case2PortValue79_0_3 : case2RowOk ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).1).2).2))
#print axioms case2PortValue79_0_3

theorem case2PortKey79_0_3 : decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey79_0_3

theorem case2PortValue79_0_4 : case2RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).2).1).1))
#print axioms case2PortValue79_0_4

theorem case2PortKey79_0_4 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey79_0_4

theorem case2PortValue79_0_5 : case2RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).2).1).2))
#print axioms case2PortValue79_0_5

theorem case2PortKey79_0_5 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey79_0_5

theorem case2PortValue79_0_6 : case2RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).2).2).1))
#print axioms case2PortValue79_0_6

theorem case2PortKey79_0_6 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey79_0_6

theorem case2PortValue79_0_7 : case2RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 79 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue79_0_0_batch).2).2).2))
#print axioms case2PortValue79_0_7

theorem case2PortKey79_0_7 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey79_0_7

theorem case2PortValues79Part0 : case2R79Part0.all case2RowOk = true := by
  simp only [case2R79Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue79_0_0, case2PortValue79_0_1, case2PortValue79_0_2, case2PortValue79_0_3, case2PortValue79_0_4, case2PortValue79_0_5, case2PortValue79_0_6, case2PortValue79_0_7]
#print axioms case2PortValues79Part0

theorem case2PortKeys79Part0 : case2R79Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R79Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey79_0_0, case2PortKey79_0_1, case2PortKey79_0_2, case2PortKey79_0_3, case2PortKey79_0_4, case2PortKey79_0_5, case2PortKey79_0_6, case2PortKey79_0_7, True.intro⟩
#print axioms case2PortKeys79Part0

theorem case2PortValues79 : case2R79.all case2RowOk = true := case2PortValues79Part0
#print axioms case2PortValues79

theorem case2PortKeys79 : case2R79.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys79Part0
#print axioms case2PortKeys79

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue80_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry102.2) && ((sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry154.2))) && (((sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry157.2)) && ((sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 80) case2BEntry158.2)))) = true := by decide +kernel

theorem case2PortValue80_0_0 : case2RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).1).1))
#print axioms case2PortValue80_0_0

theorem case2PortKey80_0_0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey80_0_0

theorem case2PortValue80_0_1 : case2RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).1).2).1))
#print axioms case2PortValue80_0_1

theorem case2PortKey80_0_1 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey80_0_1

theorem case2PortValue80_0_2 : case2RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).1).2).2))
#print axioms case2PortValue80_0_2

theorem case2PortKey80_0_2 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey80_0_2

theorem case2PortValue80_0_3 : case2RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).2).1).1))
#print axioms case2PortValue80_0_3

theorem case2PortKey80_0_3 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey80_0_3

theorem case2PortValue80_0_4 : case2RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).2).1).2))
#print axioms case2PortValue80_0_4

theorem case2PortKey80_0_4 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey80_0_4

theorem case2PortValue80_0_5 : case2RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).2).2).1))
#print axioms case2PortValue80_0_5

theorem case2PortKey80_0_5 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey80_0_5

theorem case2PortValue80_0_6 : case2RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 80 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue80_0_0_batch).2).2).2))
#print axioms case2PortValue80_0_6

theorem case2PortKey80_0_6 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey80_0_6

theorem case2PortValues80Part0 : case2R80Part0.all case2RowOk = true := by
  simp only [case2R80Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue80_0_0, case2PortValue80_0_1, case2PortValue80_0_2, case2PortValue80_0_3, case2PortValue80_0_4, case2PortValue80_0_5, case2PortValue80_0_6]
#print axioms case2PortValues80Part0

theorem case2PortKeys80Part0 : case2R80Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R80Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey80_0_0, case2PortKey80_0_1, case2PortKey80_0_2, case2PortKey80_0_3, case2PortKey80_0_4, case2PortKey80_0_5, case2PortKey80_0_6, True.intro⟩
#print axioms case2PortKeys80Part0

theorem case2PortValues80 : case2R80.all case2RowOk = true := case2PortValues80Part0
#print axioms case2PortValues80

theorem case2PortKeys80 : case2R80.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys80Part0
#print axioms case2PortKeys80

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue81_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry156.2)) && ((sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry161.2)))) = true := by decide +kernel

theorem case2PortValue81_0_0 : case2RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).1).1).1))
#print axioms case2PortValue81_0_0

theorem case2PortKey81_0_0 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey81_0_0

theorem case2PortValue81_0_1 : case2RowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).1).1).2))
#print axioms case2PortValue81_0_1

theorem case2PortKey81_0_1 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey81_0_1

theorem case2PortValue81_0_2 : case2RowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).1).2).1))
#print axioms case2PortValue81_0_2

theorem case2PortKey81_0_2 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey81_0_2

theorem case2PortValue81_0_3 : case2RowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).1).2).2))
#print axioms case2PortValue81_0_3

theorem case2PortKey81_0_3 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey81_0_3

theorem case2PortValue81_0_4 : case2RowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).2).1).1))
#print axioms case2PortValue81_0_4

theorem case2PortKey81_0_4 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey81_0_4

theorem case2PortValue81_0_5 : case2RowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).2).1).2))
#print axioms case2PortValue81_0_5

theorem case2PortKey81_0_5 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey81_0_5

theorem case2PortValue81_0_6 : case2RowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).2).2).1))
#print axioms case2PortValue81_0_6

theorem case2PortKey81_0_6 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey81_0_6

theorem case2PortValue81_0_7 : case2RowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue81_0_0_batch).2).2).2))
#print axioms case2PortValue81_0_7

theorem case2PortKey81_0_7 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey81_0_7

theorem case2PortValues81Part0 : case2R81Part0.all case2RowOk = true := by
  simp only [case2R81Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue81_0_0, case2PortValue81_0_1, case2PortValue81_0_2, case2PortValue81_0_3, case2PortValue81_0_4, case2PortValue81_0_5, case2PortValue81_0_6, case2PortValue81_0_7]
#print axioms case2PortValues81Part0

theorem case2PortKeys81Part0 : case2R81Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R81Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey81_0_0, case2PortKey81_0_1, case2PortKey81_0_2, case2PortKey81_0_3, case2PortKey81_0_4, case2PortKey81_0_5, case2PortKey81_0_6, case2PortKey81_0_7, True.intro⟩
#print axioms case2PortKeys81Part0

private theorem case2PortValue81_1_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 81) case2BEntry162.2) = true := by decide +kernel

theorem case2PortValue81_1_0 : case2RowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 81 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero case2PortValue81_1_0_batch))
#print axioms case2PortValue81_1_0

theorem case2PortKey81_1_0 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey81_1_0

theorem case2PortValues81Part1 : case2R81Part1.all case2RowOk = true := by
  simp only [case2R81Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue81_1_0]
#print axioms case2PortValues81Part1

theorem case2PortKeys81Part1 : case2R81Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R81Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey81_1_0, True.intro⟩
#print axioms case2PortKeys81Part1

theorem case2PortValues81 : case2R81.all case2RowOk = true := by
  simp only [case2R81, List.all_append, Bool.true_and, case2PortValues81Part0, case2PortValues81Part1]
#print axioms case2PortValues81

theorem case2PortKeys81 : case2R81.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R81, List.all_append, Bool.true_and, case2PortKeys81Part0, case2PortKeys81Part1]
#print axioms case2PortKeys81

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue82_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry158.2)))) = true := by decide +kernel

theorem case2PortValue82_0_0 : case2RowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).1).1).1))
#print axioms case2PortValue82_0_0

theorem case2PortKey82_0_0 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey82_0_0

theorem case2PortValue82_0_1 : case2RowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).1).1).2))
#print axioms case2PortValue82_0_1

theorem case2PortKey82_0_1 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey82_0_1

theorem case2PortValue82_0_2 : case2RowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).1).2).1))
#print axioms case2PortValue82_0_2

theorem case2PortKey82_0_2 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey82_0_2

theorem case2PortValue82_0_3 : case2RowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).1).2).2))
#print axioms case2PortValue82_0_3

theorem case2PortKey82_0_3 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey82_0_3

theorem case2PortValue82_0_4 : case2RowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).2).1).1))
#print axioms case2PortValue82_0_4

theorem case2PortKey82_0_4 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey82_0_4

theorem case2PortValue82_0_5 : case2RowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).2).1).2))
#print axioms case2PortValue82_0_5

theorem case2PortKey82_0_5 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey82_0_5

theorem case2PortValue82_0_6 : case2RowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).2).2).1))
#print axioms case2PortValue82_0_6

theorem case2PortKey82_0_6 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey82_0_6

theorem case2PortValue82_0_7 : case2RowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_0_0_batch).2).2).2))
#print axioms case2PortValue82_0_7

theorem case2PortKey82_0_7 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey82_0_7

theorem case2PortValues82Part0 : case2R82Part0.all case2RowOk = true := by
  simp only [case2R82Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue82_0_0, case2PortValue82_0_1, case2PortValue82_0_2, case2PortValue82_0_3, case2PortValue82_0_4, case2PortValue82_0_5, case2PortValue82_0_6, case2PortValue82_0_7]
#print axioms case2PortValues82Part0

theorem case2PortKeys82Part0 : case2R82Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R82Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey82_0_0, case2PortKey82_0_1, case2PortKey82_0_2, case2PortKey82_0_3, case2PortKey82_0_4, case2PortKey82_0_5, case2PortKey82_0_6, case2PortKey82_0_7, True.intro⟩
#print axioms case2PortKeys82Part0

private theorem case2PortValue82_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry161.2) && ((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry165.2) && (sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry162.2))) && ((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry166.2) && ((sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry173.2) && (sparseRow (case2LookupBlock case2BlockCache 82) case2BEntry159.2)))) = true := by decide +kernel

theorem case2PortValue82_1_0 : case2RowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue82_1_0_batch).1).1))
#print axioms case2PortValue82_1_0

theorem case2PortKey82_1_0 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey82_1_0

theorem case2PortValue82_1_1 : case2RowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_1_0_batch).1).2).1))
#print axioms case2PortValue82_1_1

theorem case2PortKey82_1_1 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey82_1_1

theorem case2PortValue82_1_2 : case2RowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_1_0_batch).1).2).2))
#print axioms case2PortValue82_1_2

theorem case2PortKey82_1_2 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey82_1_2

theorem case2PortValue82_1_3 : case2RowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue82_1_0_batch).2).1))
#print axioms case2PortValue82_1_3

theorem case2PortKey82_1_3 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey82_1_3

theorem case2PortValue82_1_4 : case2RowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_1_0_batch).2).2).1))
#print axioms case2PortValue82_1_4

theorem case2PortKey82_1_4 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey82_1_4

theorem case2PortValue82_1_5 : case2RowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 82 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue82_1_0_batch).2).2).2))
#print axioms case2PortValue82_1_5

theorem case2PortKey82_1_5 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey82_1_5

theorem case2PortValues82Part1 : case2R82Part1.all case2RowOk = true := by
  simp only [case2R82Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue82_1_0, case2PortValue82_1_1, case2PortValue82_1_2, case2PortValue82_1_3, case2PortValue82_1_4, case2PortValue82_1_5]
#print axioms case2PortValues82Part1

theorem case2PortKeys82Part1 : case2R82Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R82Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey82_1_0, case2PortKey82_1_1, case2PortKey82_1_2, case2PortKey82_1_3, case2PortKey82_1_4, case2PortKey82_1_5, True.intro⟩
#print axioms case2PortKeys82Part1

theorem case2PortValues82 : case2R82.all case2RowOk = true := by
  simp only [case2R82, List.all_append, Bool.true_and, case2PortValues82Part0, case2PortValues82Part1]
#print axioms case2PortValues82

theorem case2PortKeys82 : case2R82.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R82, List.all_append, Bool.true_and, case2PortKeys82Part0, case2PortKeys82Part1]
#print axioms case2PortKeys82

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue83_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry169.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry156.2)))) = true := by decide +kernel

theorem case2PortValue83_0_0 : case2RowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).1).1).1))
#print axioms case2PortValue83_0_0

theorem case2PortKey83_0_0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey83_0_0

theorem case2PortValue83_0_1 : case2RowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).1).1).2))
#print axioms case2PortValue83_0_1

theorem case2PortKey83_0_1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey83_0_1

theorem case2PortValue83_0_2 : case2RowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).1).2).1))
#print axioms case2PortValue83_0_2

theorem case2PortKey83_0_2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey83_0_2

theorem case2PortValue83_0_3 : case2RowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).1).2).2))
#print axioms case2PortValue83_0_3

theorem case2PortKey83_0_3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey83_0_3

theorem case2PortValue83_0_4 : case2RowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).2).1).1))
#print axioms case2PortValue83_0_4

theorem case2PortKey83_0_4 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey83_0_4

theorem case2PortValue83_0_5 : case2RowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).2).1).2))
#print axioms case2PortValue83_0_5

theorem case2PortKey83_0_5 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey83_0_5

theorem case2PortValue83_0_6 : case2RowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry169 case2PortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).2).2).1))
#print axioms case2PortValue83_0_6

theorem case2PortKey83_0_6 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey83_0_6

theorem case2PortValue83_0_7 : case2RowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_0_0_batch).2).2).2))
#print axioms case2PortValue83_0_7

theorem case2PortKey83_0_7 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey83_0_7

theorem case2PortValues83Part0 : case2R83Part0.all case2RowOk = true := by
  simp only [case2R83Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue83_0_0, case2PortValue83_0_1, case2PortValue83_0_2, case2PortValue83_0_3, case2PortValue83_0_4, case2PortValue83_0_5, case2PortValue83_0_6, case2PortValue83_0_7]
#print axioms case2PortValues83Part0

theorem case2PortKeys83Part0 : case2R83Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R83Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey83_0_0, case2PortKey83_0_1, case2PortKey83_0_2, case2PortKey83_0_3, case2PortKey83_0_4, case2PortKey83_0_5, case2PortKey83_0_6, case2PortKey83_0_7, True.intro⟩
#print axioms case2PortKeys83Part0

private theorem case2PortValue83_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry161.2)) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry165.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry170.2))) && (((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry166.2)) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry171.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry172.2)))) = true := by decide +kernel

theorem case2PortValue83_1_0 : case2RowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).1).1).1))
#print axioms case2PortValue83_1_0

theorem case2PortKey83_1_0 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey83_1_0

theorem case2PortValue83_1_1 : case2RowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).1).1).2))
#print axioms case2PortValue83_1_1

theorem case2PortKey83_1_1 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey83_1_1

theorem case2PortValue83_1_2 : case2RowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).1).2).1))
#print axioms case2PortValue83_1_2

theorem case2PortKey83_1_2 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey83_1_2

theorem case2PortValue83_1_3 : case2RowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry170 case2PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).1).2).2))
#print axioms case2PortValue83_1_3

theorem case2PortKey83_1_3 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey83_1_3

theorem case2PortValue83_1_4 : case2RowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).2).1).1))
#print axioms case2PortValue83_1_4

theorem case2PortKey83_1_4 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey83_1_4

theorem case2PortValue83_1_5 : case2RowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).2).1).2))
#print axioms case2PortValue83_1_5

theorem case2PortKey83_1_5 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey83_1_5

theorem case2PortValue83_1_6 : case2RowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry171 case2PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).2).2).1))
#print axioms case2PortValue83_1_6

theorem case2PortKey83_1_6 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey83_1_6

theorem case2PortValue83_1_7 : case2RowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry172 case2PortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_1_0_batch).2).2).2))
#print axioms case2PortValue83_1_7

theorem case2PortKey83_1_7 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey83_1_7

theorem case2PortValues83Part1 : case2R83Part1.all case2RowOk = true := by
  simp only [case2R83Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue83_1_0, case2PortValue83_1_1, case2PortValue83_1_2, case2PortValue83_1_3, case2PortValue83_1_4, case2PortValue83_1_5, case2PortValue83_1_6, case2PortValue83_1_7]
#print axioms case2PortValues83Part1

theorem case2PortKeys83Part1 : case2R83Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R83Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey83_1_0, case2PortKey83_1_1, case2PortKey83_1_2, case2PortKey83_1_3, case2PortKey83_1_4, case2PortKey83_1_5, case2PortKey83_1_6, case2PortKey83_1_7, True.intro⟩
#print axioms case2PortKeys83Part1

private theorem case2PortValue83_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry173.2) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry181.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry182.2))) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry183.2) && ((sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 83) case2BEntry163.2)))) = true := by decide +kernel

theorem case2PortValue83_2_0 : case2RowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue83_2_0_batch).1).1))
#print axioms case2PortValue83_2_0

theorem case2PortKey83_2_0 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey83_2_0

theorem case2PortValue83_2_1 : case2RowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry181 case2PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_2_0_batch).1).2).1))
#print axioms case2PortValue83_2_1

theorem case2PortKey83_2_1 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey83_2_1

theorem case2PortValue83_2_2 : case2RowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry182 case2PortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_2_0_batch).1).2).2))
#print axioms case2PortValue83_2_2

theorem case2PortKey83_2_2 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem182)
#print axioms case2PortKey83_2_2

theorem case2PortValue83_2_3 : case2RowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry183 case2PortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue83_2_0_batch).2).1))
#print axioms case2PortValue83_2_3

theorem case2PortKey83_2_3 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem183)
#print axioms case2PortKey83_2_3

theorem case2PortValue83_2_4 : case2RowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_2_0_batch).2).2).1))
#print axioms case2PortValue83_2_4

theorem case2PortKey83_2_4 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey83_2_4

theorem case2PortValue83_2_5 : case2RowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 83 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue83_2_0_batch).2).2).2))
#print axioms case2PortValue83_2_5

theorem case2PortKey83_2_5 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey83_2_5

theorem case2PortValues83Part2 : case2R83Part2.all case2RowOk = true := by
  simp only [case2R83Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue83_2_0, case2PortValue83_2_1, case2PortValue83_2_2, case2PortValue83_2_3, case2PortValue83_2_4, case2PortValue83_2_5]
#print axioms case2PortValues83Part2

theorem case2PortKeys83Part2 : case2R83Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R83Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey83_2_0, case2PortKey83_2_1, case2PortKey83_2_2, case2PortKey83_2_3, case2PortKey83_2_4, case2PortKey83_2_5, True.intro⟩
#print axioms case2PortKeys83Part2

theorem case2PortValues83 : case2R83.all case2RowOk = true := by
  simp only [case2R83, List.all_append, Bool.true_and, case2PortValues83Part0, case2PortValues83Part1, case2PortValues83Part2]
#print axioms case2PortValues83

theorem case2PortKeys83 : case2R83.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R83, List.all_append, Bool.true_and, case2PortKeys83Part0, case2PortKeys83Part1, case2PortKeys83Part2]
#print axioms case2PortKeys83

end Conjectures.Erdos.P931.FourThree
