module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue84_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry107.2)) && ((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry111.2) && (sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry112.2)))) = true := by decide +kernel

theorem case2PortValue84_0_0 : case2RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).1).1).1))
#print axioms case2PortValue84_0_0

theorem case2PortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey84_0_0

theorem case2PortValue84_0_1 : case2RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).1).1).2))
#print axioms case2PortValue84_0_1

theorem case2PortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey84_0_1

theorem case2PortValue84_0_2 : case2RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).1).2).1))
#print axioms case2PortValue84_0_2

theorem case2PortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey84_0_2

theorem case2PortValue84_0_3 : case2RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).1).2).2))
#print axioms case2PortValue84_0_3

theorem case2PortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey84_0_3

theorem case2PortValue84_0_4 : case2RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).2).1).1))
#print axioms case2PortValue84_0_4

theorem case2PortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey84_0_4

theorem case2PortValue84_0_5 : case2RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry107 case2PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).2).1).2))
#print axioms case2PortValue84_0_5

theorem case2PortKey84_0_5 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey84_0_5

theorem case2PortValue84_0_6 : case2RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).2).2).1))
#print axioms case2PortValue84_0_6

theorem case2PortKey84_0_6 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey84_0_6

theorem case2PortValue84_0_7 : case2RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_0_0_batch).2).2).2))
#print axioms case2PortValue84_0_7

theorem case2PortKey84_0_7 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey84_0_7

theorem case2PortValues84Part0 : case2R84Part0.all case2RowOk = true := by
  simp only [case2R84Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue84_0_0, case2PortValue84_0_1, case2PortValue84_0_2, case2PortValue84_0_3, case2PortValue84_0_4, case2PortValue84_0_5, case2PortValue84_0_6, case2PortValue84_0_7]
#print axioms case2PortValues84Part0

theorem case2PortKeys84Part0 : case2R84Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R84Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey84_0_0, case2PortKey84_0_1, case2PortKey84_0_2, case2PortKey84_0_3, case2PortKey84_0_4, case2PortKey84_0_5, case2PortKey84_0_6, case2PortKey84_0_7, True.intro⟩
#print axioms case2PortKeys84Part0

private theorem case2PortValue84_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry113.2) && ((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry114.2) && (sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry118.2))) && ((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry119.2) && ((sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry127.2) && (sparseRow (case2LookupBlock case2BlockCache 84) case2BEntry128.2)))) = true := by decide +kernel

theorem case2PortValue84_1_0 : case2RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue84_1_0_batch).1).1))
#print axioms case2PortValue84_1_0

theorem case2PortKey84_1_0 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey84_1_0

theorem case2PortValue84_1_1 : case2RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry114 case2PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_1_0_batch).1).2).1))
#print axioms case2PortValue84_1_1

theorem case2PortKey84_1_1 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey84_1_1

theorem case2PortValue84_1_2 : case2RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_1_0_batch).1).2).2))
#print axioms case2PortValue84_1_2

theorem case2PortKey84_1_2 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey84_1_2

theorem case2PortValue84_1_3 : case2RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry119 case2PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue84_1_0_batch).2).1))
#print axioms case2PortValue84_1_3

theorem case2PortKey84_1_3 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey84_1_3

theorem case2PortValue84_1_4 : case2RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry127 case2PortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_1_0_batch).2).2).1))
#print axioms case2PortValue84_1_4

theorem case2PortKey84_1_4 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey84_1_4

theorem case2PortValue84_1_5 : case2RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 84 case2BEntry128 case2PortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue84_1_0_batch).2).2).2))
#print axioms case2PortValue84_1_5

theorem case2PortKey84_1_5 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey84_1_5

theorem case2PortValues84Part1 : case2R84Part1.all case2RowOk = true := by
  simp only [case2R84Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue84_1_0, case2PortValue84_1_1, case2PortValue84_1_2, case2PortValue84_1_3, case2PortValue84_1_4, case2PortValue84_1_5]
#print axioms case2PortValues84Part1

theorem case2PortKeys84Part1 : case2R84Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R84Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey84_1_0, case2PortKey84_1_1, case2PortKey84_1_2, case2PortKey84_1_3, case2PortKey84_1_4, case2PortKey84_1_5, True.intro⟩
#print axioms case2PortKeys84Part1

theorem case2PortValues84 : case2R84.all case2RowOk = true := by
  simp only [case2R84, List.all_append, Bool.true_and, case2PortValues84Part0, case2PortValues84Part1]
#print axioms case2PortValues84

theorem case2PortKeys84 : case2R84.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R84, List.all_append, Bool.true_and, case2PortKeys84Part0, case2PortKeys84Part1]
#print axioms case2PortKeys84

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue85_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry102.2) && ((sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry103.2) && (sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry104.2))) && (((sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry105.2) && (sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry111.2)) && ((sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry112.2) && (sparseRow (case2LookupBlock case2BlockCache 85) case2BEntry153.2)))) = true := by decide +kernel

theorem case2PortValue85_0_0 : case2RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).1).1))
#print axioms case2PortValue85_0_0

theorem case2PortKey85_0_0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey85_0_0

theorem case2PortValue85_0_1 : case2RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).1).2).1))
#print axioms case2PortValue85_0_1

theorem case2PortKey85_0_1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey85_0_1

theorem case2PortValue85_0_2 : case2RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).1).2).2))
#print axioms case2PortValue85_0_2

theorem case2PortKey85_0_2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey85_0_2

theorem case2PortValue85_0_3 : case2RowOk ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).2).1).1))
#print axioms case2PortValue85_0_3

theorem case2PortKey85_0_3 : decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey85_0_3

theorem case2PortValue85_0_4 : case2RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).2).1).2))
#print axioms case2PortValue85_0_4

theorem case2PortKey85_0_4 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey85_0_4

theorem case2PortValue85_0_5 : case2RowOk ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).2).2).1))
#print axioms case2PortValue85_0_5

theorem case2PortKey85_0_5 : decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey85_0_5

theorem case2PortValue85_0_6 : case2RowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 85 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue85_0_0_batch).2).2).2))
#print axioms case2PortValue85_0_6

theorem case2PortKey85_0_6 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey85_0_6

theorem case2PortValues85Part0 : case2R85Part0.all case2RowOk = true := by
  simp only [case2R85Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue85_0_0, case2PortValue85_0_1, case2PortValue85_0_2, case2PortValue85_0_3, case2PortValue85_0_4, case2PortValue85_0_5, case2PortValue85_0_6]
#print axioms case2PortValues85Part0

theorem case2PortKeys85Part0 : case2R85Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R85Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey85_0_0, case2PortKey85_0_1, case2PortKey85_0_2, case2PortKey85_0_3, case2PortKey85_0_4, case2PortKey85_0_5, case2PortKey85_0_6, True.intro⟩
#print axioms case2PortKeys85Part0

theorem case2PortValues85 : case2R85.all case2RowOk = true := case2PortValues85Part0
#print axioms case2PortValues85

theorem case2PortKeys85 : case2R85.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys85Part0
#print axioms case2PortKeys85

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue86_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 86) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 86) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 86) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 86) case2BEntry154.2))) = true := by decide +kernel

theorem case2PortValue86_0_0 : case2RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 86 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue86_0_0_batch).1).1))
#print axioms case2PortValue86_0_0

theorem case2PortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey86_0_0

theorem case2PortValue86_0_1 : case2RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 86 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue86_0_0_batch).1).2))
#print axioms case2PortValue86_0_1

theorem case2PortKey86_0_1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey86_0_1

theorem case2PortValue86_0_2 : case2RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 86 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue86_0_0_batch).2).1))
#print axioms case2PortValue86_0_2

theorem case2PortKey86_0_2 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey86_0_2

theorem case2PortValue86_0_3 : case2RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 86 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue86_0_0_batch).2).2))
#print axioms case2PortValue86_0_3

theorem case2PortKey86_0_3 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey86_0_3

theorem case2PortValues86Part0 : case2R86Part0.all case2RowOk = true := by
  simp only [case2R86Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue86_0_0, case2PortValue86_0_1, case2PortValue86_0_2, case2PortValue86_0_3]
#print axioms case2PortValues86Part0

theorem case2PortKeys86Part0 : case2R86Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R86Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey86_0_0, case2PortKey86_0_1, case2PortKey86_0_2, case2PortKey86_0_3, True.intro⟩
#print axioms case2PortKeys86Part0

theorem case2PortValues86 : case2R86.all case2RowOk = true := case2PortValues86Part0
#print axioms case2PortValues86

theorem case2PortKeys86 : case2R86.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys86Part0
#print axioms case2PortKeys86

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue87_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 87) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 87) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 87) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 87) case2BEntry156.2))) = true := by decide +kernel

theorem case2PortValue87_0_0 : case2RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 87 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue87_0_0_batch).1).1))
#print axioms case2PortValue87_0_0

theorem case2PortKey87_0_0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey87_0_0

theorem case2PortValue87_0_1 : case2RowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 87 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue87_0_0_batch).1).2))
#print axioms case2PortValue87_0_1

theorem case2PortKey87_0_1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey87_0_1

theorem case2PortValue87_0_2 : case2RowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 87 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue87_0_0_batch).2).1))
#print axioms case2PortValue87_0_2

theorem case2PortKey87_0_2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey87_0_2

theorem case2PortValue87_0_3 : case2RowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 87 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue87_0_0_batch).2).2))
#print axioms case2PortValue87_0_3

theorem case2PortKey87_0_3 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey87_0_3

theorem case2PortValues87Part0 : case2R87Part0.all case2RowOk = true := by
  simp only [case2R87Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue87_0_0, case2PortValue87_0_1, case2PortValue87_0_2, case2PortValue87_0_3]
#print axioms case2PortValues87Part0

theorem case2PortKeys87Part0 : case2R87Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R87Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey87_0_0, case2PortKey87_0_1, case2PortKey87_0_2, case2PortKey87_0_3, True.intro⟩
#print axioms case2PortKeys87Part0

theorem case2PortValues87 : case2R87.all case2RowOk = true := case2PortValues87Part0
#print axioms case2PortValues87

theorem case2PortKeys87 : case2R87.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys87Part0
#print axioms case2PortKeys87

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue88_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 88) case2BEntry153.2) && ((sparseRow (case2LookupBlock case2BlockCache 88) case2BEntry154.2) && (sparseRow (case2LookupBlock case2BlockCache 88) case2BEntry155.2))) && ((sparseRow (case2LookupBlock case2BlockCache 88) case2BEntry157.2) && ((sparseRow (case2LookupBlock case2BlockCache 88) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 88) case2BEntry158.2)))) = true := by decide +kernel

theorem case2PortValue88_0_0 : case2RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 88 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue88_0_0_batch).1).1))
#print axioms case2PortValue88_0_0

theorem case2PortKey88_0_0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey88_0_0

theorem case2PortValue88_0_1 : case2RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 88 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue88_0_0_batch).1).2).1))
#print axioms case2PortValue88_0_1

theorem case2PortKey88_0_1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey88_0_1

theorem case2PortValue88_0_2 : case2RowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 88 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue88_0_0_batch).1).2).2))
#print axioms case2PortValue88_0_2

theorem case2PortKey88_0_2 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey88_0_2

theorem case2PortValue88_0_3 : case2RowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 88 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue88_0_0_batch).2).1))
#print axioms case2PortValue88_0_3

theorem case2PortKey88_0_3 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey88_0_3

theorem case2PortValue88_0_4 : case2RowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 88 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue88_0_0_batch).2).2).1))
#print axioms case2PortValue88_0_4

theorem case2PortKey88_0_4 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey88_0_4

theorem case2PortValue88_0_5 : case2RowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 88 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue88_0_0_batch).2).2).2))
#print axioms case2PortValue88_0_5

theorem case2PortKey88_0_5 : decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey88_0_5

theorem case2PortValues88Part0 : case2R88Part0.all case2RowOk = true := by
  simp only [case2R88Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue88_0_0, case2PortValue88_0_1, case2PortValue88_0_2, case2PortValue88_0_3, case2PortValue88_0_4, case2PortValue88_0_5]
#print axioms case2PortValues88Part0

theorem case2PortKeys88Part0 : case2R88Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R88Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey88_0_0, case2PortKey88_0_1, case2PortKey88_0_2, case2PortKey88_0_3, case2PortKey88_0_4, case2PortKey88_0_5, True.intro⟩
#print axioms case2PortKeys88Part0

theorem case2PortValues88 : case2R88.all case2RowOk = true := case2PortValues88Part0
#print axioms case2PortValues88

theorem case2PortKeys88 : case2R88.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys88Part0
#print axioms case2PortKeys88

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue89_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry156.2)) && ((sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry161.2)))) = true := by decide +kernel

theorem case2PortValue89_0_0 : case2RowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).1).1).1))
#print axioms case2PortValue89_0_0

theorem case2PortKey89_0_0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey89_0_0

theorem case2PortValue89_0_1 : case2RowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).1).1).2))
#print axioms case2PortValue89_0_1

theorem case2PortKey89_0_1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey89_0_1

theorem case2PortValue89_0_2 : case2RowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).1).2).1))
#print axioms case2PortValue89_0_2

theorem case2PortKey89_0_2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey89_0_2

theorem case2PortValue89_0_3 : case2RowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).1).2).2))
#print axioms case2PortValue89_0_3

theorem case2PortKey89_0_3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey89_0_3

theorem case2PortValue89_0_4 : case2RowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).2).1).1))
#print axioms case2PortValue89_0_4

theorem case2PortKey89_0_4 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey89_0_4

theorem case2PortValue89_0_5 : case2RowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).2).1).2))
#print axioms case2PortValue89_0_5

theorem case2PortKey89_0_5 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey89_0_5

theorem case2PortValue89_0_6 : case2RowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).2).2).1))
#print axioms case2PortValue89_0_6

theorem case2PortKey89_0_6 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey89_0_6

theorem case2PortValue89_0_7 : case2RowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue89_0_0_batch).2).2).2))
#print axioms case2PortValue89_0_7

theorem case2PortKey89_0_7 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey89_0_7

theorem case2PortValues89Part0 : case2R89Part0.all case2RowOk = true := by
  simp only [case2R89Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue89_0_0, case2PortValue89_0_1, case2PortValue89_0_2, case2PortValue89_0_3, case2PortValue89_0_4, case2PortValue89_0_5, case2PortValue89_0_6, case2PortValue89_0_7]
#print axioms case2PortValues89Part0

theorem case2PortKeys89Part0 : case2R89Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R89Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey89_0_0, case2PortKey89_0_1, case2PortKey89_0_2, case2PortKey89_0_3, case2PortKey89_0_4, case2PortKey89_0_5, case2PortKey89_0_6, case2PortKey89_0_7, True.intro⟩
#print axioms case2PortKeys89Part0

private theorem case2PortValue89_1_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 89) case2BEntry162.2) = true := by decide +kernel

theorem case2PortValue89_1_0 : case2RowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 89 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero case2PortValue89_1_0_batch))
#print axioms case2PortValue89_1_0

theorem case2PortKey89_1_0 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey89_1_0

theorem case2PortValues89Part1 : case2R89Part1.all case2RowOk = true := by
  simp only [case2R89Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue89_1_0]
#print axioms case2PortValues89Part1

theorem case2PortKeys89Part1 : case2R89Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R89Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey89_1_0, True.intro⟩
#print axioms case2PortKeys89Part1

theorem case2PortValues89 : case2R89.all case2RowOk = true := by
  simp only [case2R89, List.all_append, Bool.true_and, case2PortValues89Part0, case2PortValues89Part1]
#print axioms case2PortValues89

theorem case2PortKeys89 : case2R89.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R89, List.all_append, Bool.true_and, case2PortKeys89Part0, case2PortKeys89Part1]
#print axioms case2PortKeys89

end Conjectures.Erdos.P931.FourThree
