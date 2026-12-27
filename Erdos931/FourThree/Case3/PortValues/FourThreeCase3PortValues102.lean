module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue102_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry149.2)) && ((sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry150.2) && (sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry151.2)))) = true := by decide +kernel

theorem case3PortValue102_0_0 : case3RowOk ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).1).1).1))
#print axioms case3PortValue102_0_0

theorem case3PortKey102_0_0 : decide (((102,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey102_0_0

theorem case3PortValue102_0_1 : case3RowOk ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).1).1).2))
#print axioms case3PortValue102_0_1

theorem case3PortKey102_0_1 : decide (((102,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey102_0_1

theorem case3PortValue102_0_2 : case3RowOk ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).1).2).1))
#print axioms case3PortValue102_0_2

theorem case3PortKey102_0_2 : decide (((102,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey102_0_2

theorem case3PortValue102_0_3 : case3RowOk ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).1).2).2))
#print axioms case3PortValue102_0_3

theorem case3PortKey102_0_3 : decide (((102,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey102_0_3

theorem case3PortValue102_0_4 : case3RowOk ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).2).1).1))
#print axioms case3PortValue102_0_4

theorem case3PortKey102_0_4 : decide (((102,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey102_0_4

theorem case3PortValue102_0_5 : case3RowOk ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).2).1).2))
#print axioms case3PortValue102_0_5

theorem case3PortKey102_0_5 : decide (((102,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey102_0_5

theorem case3PortValue102_0_6 : case3RowOk ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).2).2).1))
#print axioms case3PortValue102_0_6

theorem case3PortKey102_0_6 : decide (((102,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey102_0_6

theorem case3PortValue102_0_7 : case3RowOk ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue102_0_0_batch).2).2).2))
#print axioms case3PortValue102_0_7

theorem case3PortKey102_0_7 : decide (((102,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey102_0_7

theorem case3PortValues102Part0 : case3R102Part0.all case3RowOk = true := by
  simp only [case3R102Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue102_0_0, case3PortValue102_0_1, case3PortValue102_0_2, case3PortValue102_0_3, case3PortValue102_0_4, case3PortValue102_0_5, case3PortValue102_0_6, case3PortValue102_0_7]
#print axioms case3PortValues102Part0

theorem case3PortKeys102Part0 : case3R102Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R102Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey102_0_0, case3PortKey102_0_1, case3PortKey102_0_2, case3PortKey102_0_3, case3PortKey102_0_4, case3PortKey102_0_5, case3PortKey102_0_6, case3PortKey102_0_7, True.intro⟩
#print axioms case3PortKeys102Part0

private theorem case3PortValue102_1_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 102) case3BEntry158.2) = true := by decide +kernel

theorem case3PortValue102_1_0 : case3RowOk ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 102 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero case3PortValue102_1_0_batch))
#print axioms case3PortValue102_1_0

theorem case3PortKey102_1_0 : decide (((102,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey102_1_0

theorem case3PortValues102Part1 : case3R102Part1.all case3RowOk = true := by
  simp only [case3R102Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue102_1_0]
#print axioms case3PortValues102Part1

theorem case3PortKeys102Part1 : case3R102Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R102Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey102_1_0, True.intro⟩
#print axioms case3PortKeys102Part1

theorem case3PortValues102 : case3R102.all case3RowOk = true := by
  simp only [case3R102, List.all_append, Bool.true_and, case3PortValues102Part0, case3PortValues102Part1]
#print axioms case3PortValues102

theorem case3PortKeys102 : case3R102.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R102, List.all_append, Bool.true_and, case3PortKeys102Part0, case3PortKeys102Part1]
#print axioms case3PortKeys102

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue103_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 103) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 103) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 103) case3BEntry140.2) && ((sparseRow (case3LookupBlock case3BlockCache 103) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 103) case3BEntry207.2)))) = true := by decide +kernel

theorem case3PortValue103_0_0 : case3RowOk ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 103 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue103_0_0_batch).1).1))
#print axioms case3PortValue103_0_0

theorem case3PortKey103_0_0 : decide (((103,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey103_0_0

theorem case3PortValue103_0_1 : case3RowOk ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 103 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue103_0_0_batch).1).2))
#print axioms case3PortValue103_0_1

theorem case3PortKey103_0_1 : decide (((103,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey103_0_1

theorem case3PortValue103_0_2 : case3RowOk ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 103 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue103_0_0_batch).2).1))
#print axioms case3PortValue103_0_2

theorem case3PortKey103_0_2 : decide (((103,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey103_0_2

theorem case3PortValue103_0_3 : case3RowOk ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 103 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue103_0_0_batch).2).2).1))
#print axioms case3PortValue103_0_3

theorem case3PortKey103_0_3 : decide (((103,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey103_0_3

theorem case3PortValue103_0_4 : case3RowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 103 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue103_0_0_batch).2).2).2))
#print axioms case3PortValue103_0_4

theorem case3PortKey103_0_4 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey103_0_4

theorem case3PortValues103Part0 : case3R103Part0.all case3RowOk = true := by
  simp only [case3R103Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue103_0_0, case3PortValue103_0_1, case3PortValue103_0_2, case3PortValue103_0_3, case3PortValue103_0_4]
#print axioms case3PortValues103Part0

theorem case3PortKeys103Part0 : case3R103Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R103Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey103_0_0, case3PortKey103_0_1, case3PortKey103_0_2, case3PortKey103_0_3, case3PortKey103_0_4, True.intro⟩
#print axioms case3PortKeys103Part0

theorem case3PortValues103 : case3R103.all case3RowOk = true := case3PortValues103Part0
#print axioms case3PortValues103

theorem case3PortKeys103 : case3R103.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys103Part0
#print axioms case3PortKeys103

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue104_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 104) case3BEntry138.2) && ((sparseRow (case3LookupBlock case3BlockCache 104) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 104) case3BEntry208.2))) = true := by decide +kernel

theorem case3PortValue104_0_0 : case3RowOk ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 104 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue104_0_0_batch).1))
#print axioms case3PortValue104_0_0

theorem case3PortKey104_0_0 : decide (((104,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey104_0_0

theorem case3PortValue104_0_1 : case3RowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 104 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue104_0_0_batch).2).1))
#print axioms case3PortValue104_0_1

theorem case3PortKey104_0_1 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey104_0_1

theorem case3PortValue104_0_2 : case3RowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 104 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue104_0_0_batch).2).2))
#print axioms case3PortValue104_0_2

theorem case3PortKey104_0_2 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey104_0_2

theorem case3PortValues104Part0 : case3R104Part0.all case3RowOk = true := by
  simp only [case3R104Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue104_0_0, case3PortValue104_0_1, case3PortValue104_0_2]
#print axioms case3PortValues104Part0

theorem case3PortKeys104Part0 : case3R104Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R104Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey104_0_0, case3PortKey104_0_1, case3PortKey104_0_2, True.intro⟩
#print axioms case3PortKeys104Part0

theorem case3PortValues104 : case3R104.all case3RowOk = true := case3PortValues104Part0
#print axioms case3PortValues104

theorem case3PortKeys104 : case3R104.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys104Part0
#print axioms case3PortKeys104

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue105_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 105) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 105) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 105) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 105) case3BEntry213.2))) = true := by decide +kernel

theorem case3PortValue105_0_0 : case3RowOk ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 105 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue105_0_0_batch).1).1))
#print axioms case3PortValue105_0_0

theorem case3PortKey105_0_0 : decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey105_0_0

theorem case3PortValue105_0_1 : case3RowOk ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 105 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue105_0_0_batch).1).2))
#print axioms case3PortValue105_0_1

theorem case3PortKey105_0_1 : decide (((105,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey105_0_1

theorem case3PortValue105_0_2 : case3RowOk ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 105 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue105_0_0_batch).2).1))
#print axioms case3PortValue105_0_2

theorem case3PortKey105_0_2 : decide (((105,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey105_0_2

theorem case3PortValue105_0_3 : case3RowOk ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 105 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue105_0_0_batch).2).2))
#print axioms case3PortValue105_0_3

theorem case3PortKey105_0_3 : decide (((105,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey105_0_3

theorem case3PortValues105Part0 : case3R105Part0.all case3RowOk = true := by
  simp only [case3R105Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue105_0_0, case3PortValue105_0_1, case3PortValue105_0_2, case3PortValue105_0_3]
#print axioms case3PortValues105Part0

theorem case3PortKeys105Part0 : case3R105Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R105Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey105_0_0, case3PortKey105_0_1, case3PortKey105_0_2, case3PortKey105_0_3, True.intro⟩
#print axioms case3PortKeys105Part0

theorem case3PortValues105 : case3R105.all case3RowOk = true := case3PortValues105Part0
#print axioms case3PortValues105

theorem case3PortKeys105 : case3R105.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys105Part0
#print axioms case3PortKeys105

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue106_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 106) case3BEntry207.2) && ((sparseRow (case3LookupBlock case3BlockCache 106) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 106) case3BEntry209.2))) && ((sparseRow (case3LookupBlock case3BlockCache 106) case3BEntry210.2) && ((sparseRow (case3LookupBlock case3BlockCache 106) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 106) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue106_0_0 : case3RowOk ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 106 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue106_0_0_batch).1).1))
#print axioms case3PortValue106_0_0

theorem case3PortKey106_0_0 : decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey106_0_0

theorem case3PortValue106_0_1 : case3RowOk ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 106 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue106_0_0_batch).1).2).1))
#print axioms case3PortValue106_0_1

theorem case3PortKey106_0_1 : decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey106_0_1

theorem case3PortValue106_0_2 : case3RowOk ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 106 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue106_0_0_batch).1).2).2))
#print axioms case3PortValue106_0_2

theorem case3PortKey106_0_2 : decide (((106,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey106_0_2

theorem case3PortValue106_0_3 : case3RowOk ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 106 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue106_0_0_batch).2).1))
#print axioms case3PortValue106_0_3

theorem case3PortKey106_0_3 : decide (((106,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey106_0_3

theorem case3PortValue106_0_4 : case3RowOk ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 106 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue106_0_0_batch).2).2).1))
#print axioms case3PortValue106_0_4

theorem case3PortKey106_0_4 : decide (((106,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey106_0_4

theorem case3PortValue106_0_5 : case3RowOk ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 106 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue106_0_0_batch).2).2).2))
#print axioms case3PortValue106_0_5

theorem case3PortKey106_0_5 : decide (((106,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey106_0_5

theorem case3PortValues106Part0 : case3R106Part0.all case3RowOk = true := by
  simp only [case3R106Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue106_0_0, case3PortValue106_0_1, case3PortValue106_0_2, case3PortValue106_0_3, case3PortValue106_0_4, case3PortValue106_0_5]
#print axioms case3PortValues106Part0

theorem case3PortKeys106Part0 : case3R106Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R106Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey106_0_0, case3PortKey106_0_1, case3PortKey106_0_2, case3PortKey106_0_3, case3PortKey106_0_4, case3PortKey106_0_5, True.intro⟩
#print axioms case3PortKeys106Part0

theorem case3PortValues106 : case3R106.all case3RowOk = true := case3PortValues106Part0
#print axioms case3PortValues106

theorem case3PortKeys106 : case3R106.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys106Part0
#print axioms case3PortKeys106

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue107_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry213.2)) && ((sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry215.2)))) = true := by decide +kernel

theorem case3PortValue107_0_0 : case3RowOk ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).1).1).1))
#print axioms case3PortValue107_0_0

theorem case3PortKey107_0_0 : decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey107_0_0

theorem case3PortValue107_0_1 : case3RowOk ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).1).1).2))
#print axioms case3PortValue107_0_1

theorem case3PortKey107_0_1 : decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey107_0_1

theorem case3PortValue107_0_2 : case3RowOk ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).1).2).1))
#print axioms case3PortValue107_0_2

theorem case3PortKey107_0_2 : decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey107_0_2

theorem case3PortValue107_0_3 : case3RowOk ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).1).2).2))
#print axioms case3PortValue107_0_3

theorem case3PortKey107_0_3 : decide (((107,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey107_0_3

theorem case3PortValue107_0_4 : case3RowOk ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).2).1).1))
#print axioms case3PortValue107_0_4

theorem case3PortKey107_0_4 : decide (((107,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey107_0_4

theorem case3PortValue107_0_5 : case3RowOk ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).2).1).2))
#print axioms case3PortValue107_0_5

theorem case3PortKey107_0_5 : decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey107_0_5

theorem case3PortValue107_0_6 : case3RowOk ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).2).2).1))
#print axioms case3PortValue107_0_6

theorem case3PortKey107_0_6 : decide (((107,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey107_0_6

theorem case3PortValue107_0_7 : case3RowOk ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue107_0_0_batch).2).2).2))
#print axioms case3PortValue107_0_7

theorem case3PortKey107_0_7 : decide (((107,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey107_0_7

theorem case3PortValues107Part0 : case3R107Part0.all case3RowOk = true := by
  simp only [case3R107Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue107_0_0, case3PortValue107_0_1, case3PortValue107_0_2, case3PortValue107_0_3, case3PortValue107_0_4, case3PortValue107_0_5, case3PortValue107_0_6, case3PortValue107_0_7]
#print axioms case3PortValues107Part0

theorem case3PortKeys107Part0 : case3R107Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R107Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey107_0_0, case3PortKey107_0_1, case3PortKey107_0_2, case3PortKey107_0_3, case3PortKey107_0_4, case3PortKey107_0_5, case3PortKey107_0_6, case3PortKey107_0_7, True.intro⟩
#print axioms case3PortKeys107Part0

private theorem case3PortValue107_1_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 107) case3BEntry217.2) = true := by decide +kernel

theorem case3PortValue107_1_0 : case3RowOk ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 107 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero case3PortValue107_1_0_batch))
#print axioms case3PortValue107_1_0

theorem case3PortKey107_1_0 : decide (((107,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey107_1_0

theorem case3PortValues107Part1 : case3R107Part1.all case3RowOk = true := by
  simp only [case3R107Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue107_1_0]
#print axioms case3PortValues107Part1

theorem case3PortKeys107Part1 : case3R107Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R107Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey107_1_0, True.intro⟩
#print axioms case3PortKeys107Part1

theorem case3PortValues107 : case3R107.all case3RowOk = true := by
  simp only [case3R107, List.all_append, Bool.true_and, case3PortValues107Part0, case3PortValues107Part1]
#print axioms case3PortValues107

theorem case3PortKeys107 : case3R107.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R107, List.all_append, Bool.true_and, case3PortKeys107Part0, case3PortKeys107Part1]
#print axioms case3PortKeys107

end Conjectures.Erdos.P931.FourThree
