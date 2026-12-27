module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue78_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry144.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry145.2)))) = true := by decide +kernel

theorem case3PortValue78_0_0 : case3RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).1).1).1))
#print axioms case3PortValue78_0_0

theorem case3PortKey78_0_0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey78_0_0

theorem case3PortValue78_0_1 : case3RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).1).1).2))
#print axioms case3PortValue78_0_1

theorem case3PortKey78_0_1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey78_0_1

theorem case3PortValue78_0_2 : case3RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).1).2).1))
#print axioms case3PortValue78_0_2

theorem case3PortKey78_0_2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey78_0_2

theorem case3PortValue78_0_3 : case3RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).1).2).2))
#print axioms case3PortValue78_0_3

theorem case3PortKey78_0_3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey78_0_3

theorem case3PortValue78_0_4 : case3RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).2).1).1))
#print axioms case3PortValue78_0_4

theorem case3PortKey78_0_4 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey78_0_4

theorem case3PortValue78_0_5 : case3RowOk ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).2).1).2))
#print axioms case3PortValue78_0_5

theorem case3PortKey78_0_5 : decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey78_0_5

theorem case3PortValue78_0_6 : case3RowOk ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry144 case3PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).2).2).1))
#print axioms case3PortValue78_0_6

theorem case3PortKey78_0_6 : decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey78_0_6

theorem case3PortValue78_0_7 : case3RowOk ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry145 case3PortBLookup145 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_0_0_batch).2).2).2))
#print axioms case3PortValue78_0_7

theorem case3PortKey78_0_7 : decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey78_0_7

theorem case3PortValues78Part0 : case3R78Part0.all case3RowOk = true := by
  simp only [case3R78Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_0_0, case3PortValue78_0_1, case3PortValue78_0_2, case3PortValue78_0_3, case3PortValue78_0_4, case3PortValue78_0_5, case3PortValue78_0_6, case3PortValue78_0_7]
#print axioms case3PortValues78Part0

theorem case3PortKeys78Part0 : case3R78Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_0_0, case3PortKey78_0_1, case3PortKey78_0_2, case3PortKey78_0_3, case3PortKey78_0_4, case3PortKey78_0_5, case3PortKey78_0_6, case3PortKey78_0_7, True.intro⟩
#print axioms case3PortKeys78Part0

private theorem case3PortValue78_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry146.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry149.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry150.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry151.2))) && (((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry152.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry153.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry154.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry155.2)))) = true := by decide +kernel

theorem case3PortValue78_1_0 : case3RowOk ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry146 case3PortBLookup146 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).1).1).1))
#print axioms case3PortValue78_1_0

theorem case3PortKey78_1_0 : decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem146)
#print axioms case3PortKey78_1_0

theorem case3PortValue78_1_1 : case3RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).1).1).2))
#print axioms case3PortValue78_1_1

theorem case3PortKey78_1_1 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey78_1_1

theorem case3PortValue78_1_2 : case3RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).1).2).1))
#print axioms case3PortValue78_1_2

theorem case3PortKey78_1_2 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey78_1_2

theorem case3PortValue78_1_3 : case3RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).1).2).2))
#print axioms case3PortValue78_1_3

theorem case3PortKey78_1_3 : decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey78_1_3

theorem case3PortValue78_1_4 : case3RowOk ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).2).1).1))
#print axioms case3PortValue78_1_4

theorem case3PortKey78_1_4 : decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey78_1_4

theorem case3PortValue78_1_5 : case3RowOk ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry153 case3PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).2).1).2))
#print axioms case3PortValue78_1_5

theorem case3PortKey78_1_5 : decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey78_1_5

theorem case3PortValue78_1_6 : case3RowOk ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry154 case3PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).2).2).1))
#print axioms case3PortValue78_1_6

theorem case3PortKey78_1_6 : decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey78_1_6

theorem case3PortValue78_1_7 : case3RowOk ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry155 case3PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_1_0_batch).2).2).2))
#print axioms case3PortValue78_1_7

theorem case3PortKey78_1_7 : decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem155)
#print axioms case3PortKey78_1_7

theorem case3PortValues78Part1 : case3R78Part1.all case3RowOk = true := by
  simp only [case3R78Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_1_0, case3PortValue78_1_1, case3PortValue78_1_2, case3PortValue78_1_3, case3PortValue78_1_4, case3PortValue78_1_5, case3PortValue78_1_6, case3PortValue78_1_7]
#print axioms case3PortValues78Part1

theorem case3PortKeys78Part1 : case3R78Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_1_0, case3PortKey78_1_1, case3PortKey78_1_2, case3PortKey78_1_3, case3PortKey78_1_4, case3PortKey78_1_5, case3PortKey78_1_6, case3PortKey78_1_7, True.intro⟩
#print axioms case3PortKeys78Part1

private theorem case3PortValue78_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry159.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry160.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry161.2))) && (((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry162.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry165.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry166.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry167.2)))) = true := by decide +kernel

theorem case3PortValue78_2_0 : case3RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).1).1).1))
#print axioms case3PortValue78_2_0

theorem case3PortKey78_2_0 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey78_2_0

theorem case3PortValue78_2_1 : case3RowOk ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).1).1).2))
#print axioms case3PortValue78_2_1

theorem case3PortKey78_2_1 : decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey78_2_1

theorem case3PortValue78_2_2 : case3RowOk ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry160 case3PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).1).2).1))
#print axioms case3PortValue78_2_2

theorem case3PortKey78_2_2 : decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey78_2_2

theorem case3PortValue78_2_3 : case3RowOk ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry161 case3PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).1).2).2))
#print axioms case3PortValue78_2_3

theorem case3PortKey78_2_3 : decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey78_2_3

theorem case3PortValue78_2_4 : case3RowOk ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry162 case3PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).2).1).1))
#print axioms case3PortValue78_2_4

theorem case3PortKey78_2_4 : decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem162)
#print axioms case3PortKey78_2_4

theorem case3PortValue78_2_5 : case3RowOk ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry165 case3PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).2).1).2))
#print axioms case3PortValue78_2_5

theorem case3PortKey78_2_5 : decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey78_2_5

theorem case3PortValue78_2_6 : case3RowOk ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry166 case3PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).2).2).1))
#print axioms case3PortValue78_2_6

theorem case3PortKey78_2_6 : decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey78_2_6

theorem case3PortValue78_2_7 : case3RowOk ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry167 case3PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_2_0_batch).2).2).2))
#print axioms case3PortValue78_2_7

theorem case3PortKey78_2_7 : decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem167)
#print axioms case3PortKey78_2_7

theorem case3PortValues78Part2 : case3R78Part2.all case3RowOk = true := by
  simp only [case3R78Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_2_0, case3PortValue78_2_1, case3PortValue78_2_2, case3PortValue78_2_3, case3PortValue78_2_4, case3PortValue78_2_5, case3PortValue78_2_6, case3PortValue78_2_7]
#print axioms case3PortValues78Part2

theorem case3PortKeys78Part2 : case3R78Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_2_0, case3PortKey78_2_1, case3PortKey78_2_2, case3PortKey78_2_3, case3PortKey78_2_4, case3PortKey78_2_5, case3PortKey78_2_6, case3PortKey78_2_7, True.intro⟩
#print axioms case3PortKeys78Part2

private theorem case3PortValue78_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry170.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry174.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry175.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry176.2))) && (((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry177.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry180.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry181.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry187.2)))) = true := by decide +kernel

theorem case3PortValue78_3_0 : case3RowOk ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry170 case3PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).1).1).1))
#print axioms case3PortValue78_3_0

theorem case3PortKey78_3_0 : decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem170)
#print axioms case3PortKey78_3_0

theorem case3PortValue78_3_1 : case3RowOk ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry174 case3PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).1).1).2))
#print axioms case3PortValue78_3_1

theorem case3PortKey78_3_1 : decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey78_3_1

theorem case3PortValue78_3_2 : case3RowOk ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry175 case3PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).1).2).1))
#print axioms case3PortValue78_3_2

theorem case3PortKey78_3_2 : decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey78_3_2

theorem case3PortValue78_3_3 : case3RowOk ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry176 case3PortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).1).2).2))
#print axioms case3PortValue78_3_3

theorem case3PortKey78_3_3 : decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem176)
#print axioms case3PortKey78_3_3

theorem case3PortValue78_3_4 : case3RowOk ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry177 case3PortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).2).1).1))
#print axioms case3PortValue78_3_4

theorem case3PortKey78_3_4 : decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem177)
#print axioms case3PortKey78_3_4

theorem case3PortValue78_3_5 : case3RowOk ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry180 case3PortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).2).1).2))
#print axioms case3PortValue78_3_5

theorem case3PortKey78_3_5 : decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem180)
#print axioms case3PortKey78_3_5

theorem case3PortValue78_3_6 : case3RowOk ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry181 case3PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).2).2).1))
#print axioms case3PortValue78_3_6

theorem case3PortKey78_3_6 : decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem181)
#print axioms case3PortKey78_3_6

theorem case3PortValue78_3_7 : case3RowOk ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry187 case3PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_3_0_batch).2).2).2))
#print axioms case3PortValue78_3_7

theorem case3PortKey78_3_7 : decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey78_3_7

theorem case3PortValues78Part3 : case3R78Part3.all case3RowOk = true := by
  simp only [case3R78Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_3_0, case3PortValue78_3_1, case3PortValue78_3_2, case3PortValue78_3_3, case3PortValue78_3_4, case3PortValue78_3_5, case3PortValue78_3_6, case3PortValue78_3_7]
#print axioms case3PortValues78Part3

theorem case3PortKeys78Part3 : case3R78Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_3_0, case3PortKey78_3_1, case3PortKey78_3_2, case3PortKey78_3_3, case3PortKey78_3_4, case3PortKey78_3_5, case3PortKey78_3_6, case3PortKey78_3_7, True.intro⟩
#print axioms case3PortKeys78Part3

private theorem case3PortValue78_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry188.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry189.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry194.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry207.2))) && (((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry209.2)) && ((sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue78_4_0 : case3RowOk ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry188 case3PortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).1).1).1))
#print axioms case3PortValue78_4_0

theorem case3PortKey78_4_0 : decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem188)
#print axioms case3PortKey78_4_0

theorem case3PortValue78_4_1 : case3RowOk ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry189 case3PortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).1).1).2))
#print axioms case3PortValue78_4_1

theorem case3PortKey78_4_1 : decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem189)
#print axioms case3PortKey78_4_1

theorem case3PortValue78_4_2 : case3RowOk ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry194 case3PortBLookup194 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).1).2).1))
#print axioms case3PortValue78_4_2

theorem case3PortKey78_4_2 : decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem194)
#print axioms case3PortKey78_4_2

theorem case3PortValue78_4_3 : case3RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).1).2).2))
#print axioms case3PortValue78_4_3

theorem case3PortKey78_4_3 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey78_4_3

theorem case3PortValue78_4_4 : case3RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).2).1).1))
#print axioms case3PortValue78_4_4

theorem case3PortKey78_4_4 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey78_4_4

theorem case3PortValue78_4_5 : case3RowOk ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).2).1).2))
#print axioms case3PortValue78_4_5

theorem case3PortKey78_4_5 : decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey78_4_5

theorem case3PortValue78_4_6 : case3RowOk ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).2).2).1))
#print axioms case3PortValue78_4_6

theorem case3PortKey78_4_6 : decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey78_4_6

theorem case3PortValue78_4_7 : case3RowOk ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue78_4_0_batch).2).2).2))
#print axioms case3PortValue78_4_7

theorem case3PortKey78_4_7 : decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey78_4_7

theorem case3PortValues78Part4 : case3R78Part4.all case3RowOk = true := by
  simp only [case3R78Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_4_0, case3PortValue78_4_1, case3PortValue78_4_2, case3PortValue78_4_3, case3PortValue78_4_4, case3PortValue78_4_5, case3PortValue78_4_6, case3PortValue78_4_7]
#print axioms case3PortValues78Part4

theorem case3PortKeys78Part4 : case3R78Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_4_0, case3PortKey78_4_1, case3PortKey78_4_2, case3PortKey78_4_3, case3PortKey78_4_4, case3PortKey78_4_5, case3PortKey78_4_6, case3PortKey78_4_7, True.intro⟩
#print axioms case3PortKeys78Part4

private theorem case3PortValue78_5_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 78) case3BEntry214.2) = true := by decide +kernel

theorem case3PortValue78_5_0 : case3RowOk ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 78 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero case3PortValue78_5_0_batch))
#print axioms case3PortValue78_5_0

theorem case3PortKey78_5_0 : decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey78_5_0

theorem case3PortValues78Part5 : case3R78Part5.all case3RowOk = true := by
  simp only [case3R78Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_5_0]
#print axioms case3PortValues78Part5

theorem case3PortKeys78Part5 : case3R78Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_5_0, True.intro⟩
#print axioms case3PortKeys78Part5

theorem case3PortValues78 : case3R78.all case3RowOk = true := by
  simp only [case3R78, List.all_append, Bool.true_and, case3PortValues78Part0, case3PortValues78Part1, case3PortValues78Part2, case3PortValues78Part3, case3PortValues78Part4, case3PortValues78Part5]
#print axioms case3PortValues78

theorem case3PortKeys78 : case3R78.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78, List.all_append, Bool.true_and, case3PortKeys78Part0, case3PortKeys78Part1, case3PortKeys78Part2, case3PortKeys78Part3, case3PortKeys78Part4, case3PortKeys78Part5]
#print axioms case3PortKeys78

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue79_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry144.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry149.2)))) = true := by decide +kernel

theorem case3PortValue79_0_0 : case3RowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).1).1).1))
#print axioms case3PortValue79_0_0

theorem case3PortKey79_0_0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey79_0_0

theorem case3PortValue79_0_1 : case3RowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).1).1).2))
#print axioms case3PortValue79_0_1

theorem case3PortKey79_0_1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey79_0_1

theorem case3PortValue79_0_2 : case3RowOk ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).1).2).1))
#print axioms case3PortValue79_0_2

theorem case3PortKey79_0_2 : decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey79_0_2

theorem case3PortValue79_0_3 : case3RowOk ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).1).2).2))
#print axioms case3PortValue79_0_3

theorem case3PortKey79_0_3 : decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey79_0_3

theorem case3PortValue79_0_4 : case3RowOk ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).2).1).1))
#print axioms case3PortValue79_0_4

theorem case3PortKey79_0_4 : decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey79_0_4

theorem case3PortValue79_0_5 : case3RowOk ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).2).1).2))
#print axioms case3PortValue79_0_5

theorem case3PortKey79_0_5 : decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey79_0_5

theorem case3PortValue79_0_6 : case3RowOk ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry144 case3PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).2).2).1))
#print axioms case3PortValue79_0_6

theorem case3PortKey79_0_6 : decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey79_0_6

theorem case3PortValue79_0_7 : case3RowOk ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_0_0_batch).2).2).2))
#print axioms case3PortValue79_0_7

theorem case3PortKey79_0_7 : decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey79_0_7

theorem case3PortValues79Part0 : case3R79Part0.all case3RowOk = true := by
  simp only [case3R79Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_0_0, case3PortValue79_0_1, case3PortValue79_0_2, case3PortValue79_0_3, case3PortValue79_0_4, case3PortValue79_0_5, case3PortValue79_0_6, case3PortValue79_0_7]
#print axioms case3PortValues79Part0

theorem case3PortKeys79Part0 : case3R79Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_0_0, case3PortKey79_0_1, case3PortKey79_0_2, case3PortKey79_0_3, case3PortKey79_0_4, case3PortKey79_0_5, case3PortKey79_0_6, case3PortKey79_0_7, True.intro⟩
#print axioms case3PortKeys79Part0

private theorem case3PortValue79_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry150.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry151.2)) && ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry152.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry153.2))) && (((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry159.2)) && ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry160.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry165.2)))) = true := by decide +kernel

theorem case3PortValue79_1_0 : case3RowOk ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).1).1).1))
#print axioms case3PortValue79_1_0

theorem case3PortKey79_1_0 : decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey79_1_0

theorem case3PortValue79_1_1 : case3RowOk ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).1).1).2))
#print axioms case3PortValue79_1_1

theorem case3PortKey79_1_1 : decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey79_1_1

theorem case3PortValue79_1_2 : case3RowOk ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).1).2).1))
#print axioms case3PortValue79_1_2

theorem case3PortKey79_1_2 : decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey79_1_2

theorem case3PortValue79_1_3 : case3RowOk ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry153 case3PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).1).2).2))
#print axioms case3PortValue79_1_3

theorem case3PortKey79_1_3 : decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey79_1_3

theorem case3PortValue79_1_4 : case3RowOk ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).2).1).1))
#print axioms case3PortValue79_1_4

theorem case3PortKey79_1_4 : decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey79_1_4

theorem case3PortValue79_1_5 : case3RowOk ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).2).1).2))
#print axioms case3PortValue79_1_5

theorem case3PortKey79_1_5 : decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey79_1_5

theorem case3PortValue79_1_6 : case3RowOk ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry160 case3PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).2).2).1))
#print axioms case3PortValue79_1_6

theorem case3PortKey79_1_6 : decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey79_1_6

theorem case3PortValue79_1_7 : case3RowOk ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry165 case3PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_1_0_batch).2).2).2))
#print axioms case3PortValue79_1_7

theorem case3PortKey79_1_7 : decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey79_1_7

theorem case3PortValues79Part1 : case3R79Part1.all case3RowOk = true := by
  simp only [case3R79Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_1_0, case3PortValue79_1_1, case3PortValue79_1_2, case3PortValue79_1_3, case3PortValue79_1_4, case3PortValue79_1_5, case3PortValue79_1_6, case3PortValue79_1_7]
#print axioms case3PortValues79Part1

theorem case3PortKeys79Part1 : case3R79Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_1_0, case3PortKey79_1_1, case3PortKey79_1_2, case3PortKey79_1_3, case3PortKey79_1_4, case3PortKey79_1_5, case3PortKey79_1_6, case3PortKey79_1_7, True.intro⟩
#print axioms case3PortKeys79Part1

private theorem case3PortValue79_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry187.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry209.2))) && (((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry211.2)) && ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue79_2_0 : case3RowOk ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry187 case3PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).1).1).1))
#print axioms case3PortValue79_2_0

theorem case3PortKey79_2_0 : decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey79_2_0

theorem case3PortValue79_2_1 : case3RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).1).1).2))
#print axioms case3PortValue79_2_1

theorem case3PortKey79_2_1 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey79_2_1

theorem case3PortValue79_2_2 : case3RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).1).2).1))
#print axioms case3PortValue79_2_2

theorem case3PortKey79_2_2 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey79_2_2

theorem case3PortValue79_2_3 : case3RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).1).2).2))
#print axioms case3PortValue79_2_3

theorem case3PortKey79_2_3 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey79_2_3

theorem case3PortValue79_2_4 : case3RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).2).1).1))
#print axioms case3PortValue79_2_4

theorem case3PortKey79_2_4 : decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey79_2_4

theorem case3PortValue79_2_5 : case3RowOk ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).2).1).2))
#print axioms case3PortValue79_2_5

theorem case3PortKey79_2_5 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey79_2_5

theorem case3PortValue79_2_6 : case3RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).2).2).1))
#print axioms case3PortValue79_2_6

theorem case3PortKey79_2_6 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey79_2_6

theorem case3PortValue79_2_7 : case3RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue79_2_0_batch).2).2).2))
#print axioms case3PortValue79_2_7

theorem case3PortKey79_2_7 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey79_2_7

theorem case3PortValues79Part2 : case3R79Part2.all case3RowOk = true := by
  simp only [case3R79Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_2_0, case3PortValue79_2_1, case3PortValue79_2_2, case3PortValue79_2_3, case3PortValue79_2_4, case3PortValue79_2_5, case3PortValue79_2_6, case3PortValue79_2_7]
#print axioms case3PortValues79Part2

theorem case3PortKeys79Part2 : case3R79Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_2_0, case3PortKey79_2_1, case3PortKey79_2_2, case3PortKey79_2_3, case3PortKey79_2_4, case3PortKey79_2_5, case3PortKey79_2_6, case3PortKey79_2_7, True.intro⟩
#print axioms case3PortKeys79Part2

private theorem case3PortValue79_3_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 79) case3BEntry217.2)) = true := by decide +kernel

theorem case3PortValue79_3_0 : case3RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue79_3_0_batch).1))
#print axioms case3PortValue79_3_0

theorem case3PortKey79_3_0 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey79_3_0

theorem case3PortValue79_3_1 : case3RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 79 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue79_3_0_batch).2))
#print axioms case3PortValue79_3_1

theorem case3PortKey79_3_1 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey79_3_1

theorem case3PortValues79Part3 : case3R79Part3.all case3RowOk = true := by
  simp only [case3R79Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_3_0, case3PortValue79_3_1]
#print axioms case3PortValues79Part3

theorem case3PortKeys79Part3 : case3R79Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_3_0, case3PortKey79_3_1, True.intro⟩
#print axioms case3PortKeys79Part3

theorem case3PortValues79 : case3R79.all case3RowOk = true := by
  simp only [case3R79, List.all_append, Bool.true_and, case3PortValues79Part0, case3PortValues79Part1, case3PortValues79Part2, case3PortValues79Part3]
#print axioms case3PortValues79

theorem case3PortKeys79 : case3R79.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79, List.all_append, Bool.true_and, case3PortKeys79Part0, case3PortKeys79Part1, case3PortKeys79Part2, case3PortKeys79Part3]
#print axioms case3PortKeys79

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue80_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry149.2)) && ((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry150.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry151.2)))) = true := by decide +kernel

theorem case3PortValue80_0_0 : case3RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).1).1).1))
#print axioms case3PortValue80_0_0

theorem case3PortKey80_0_0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey80_0_0

theorem case3PortValue80_0_1 : case3RowOk ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).1).1).2))
#print axioms case3PortValue80_0_1

theorem case3PortKey80_0_1 : decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey80_0_1

theorem case3PortValue80_0_2 : case3RowOk ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).1).2).1))
#print axioms case3PortValue80_0_2

theorem case3PortKey80_0_2 : decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey80_0_2

theorem case3PortValue80_0_3 : case3RowOk ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).1).2).2))
#print axioms case3PortValue80_0_3

theorem case3PortKey80_0_3 : decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey80_0_3

theorem case3PortValue80_0_4 : case3RowOk ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).2).1).1))
#print axioms case3PortValue80_0_4

theorem case3PortKey80_0_4 : decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey80_0_4

theorem case3PortValue80_0_5 : case3RowOk ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).2).1).2))
#print axioms case3PortValue80_0_5

theorem case3PortKey80_0_5 : decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey80_0_5

theorem case3PortValue80_0_6 : case3RowOk ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).2).2).1))
#print axioms case3PortValue80_0_6

theorem case3PortKey80_0_6 : decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey80_0_6

theorem case3PortValue80_0_7 : case3RowOk ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_0_0_batch).2).2).2))
#print axioms case3PortValue80_0_7

theorem case3PortKey80_0_7 : decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey80_0_7

theorem case3PortValues80Part0 : case3R80Part0.all case3RowOk = true := by
  simp only [case3R80Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue80_0_0, case3PortValue80_0_1, case3PortValue80_0_2, case3PortValue80_0_3, case3PortValue80_0_4, case3PortValue80_0_5, case3PortValue80_0_6, case3PortValue80_0_7]
#print axioms case3PortValues80Part0

theorem case3PortKeys80Part0 : case3R80Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey80_0_0, case3PortKey80_0_1, case3PortKey80_0_2, case3PortKey80_0_3, case3PortKey80_0_4, case3PortKey80_0_5, case3PortKey80_0_6, case3PortKey80_0_7, True.intro⟩
#print axioms case3PortKeys80Part0

private theorem case3PortValue80_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry209.2))) && (((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry211.2)) && ((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry212.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue80_1_0 : case3RowOk ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).1).1).1))
#print axioms case3PortValue80_1_0

theorem case3PortKey80_1_0 : decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey80_1_0

theorem case3PortValue80_1_1 : case3RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).1).1).2))
#print axioms case3PortValue80_1_1

theorem case3PortKey80_1_1 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey80_1_1

theorem case3PortValue80_1_2 : case3RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).1).2).1))
#print axioms case3PortValue80_1_2

theorem case3PortKey80_1_2 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey80_1_2

theorem case3PortValue80_1_3 : case3RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).1).2).2))
#print axioms case3PortValue80_1_3

theorem case3PortKey80_1_3 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey80_1_3

theorem case3PortValue80_1_4 : case3RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).2).1).1))
#print axioms case3PortValue80_1_4

theorem case3PortKey80_1_4 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey80_1_4

theorem case3PortValue80_1_5 : case3RowOk ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).2).1).2))
#print axioms case3PortValue80_1_5

theorem case3PortKey80_1_5 : decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey80_1_5

theorem case3PortValue80_1_6 : case3RowOk ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).2).2).1))
#print axioms case3PortValue80_1_6

theorem case3PortKey80_1_6 : decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey80_1_6

theorem case3PortValue80_1_7 : case3RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_1_0_batch).2).2).2))
#print axioms case3PortValue80_1_7

theorem case3PortKey80_1_7 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey80_1_7

theorem case3PortValues80Part1 : case3R80Part1.all case3RowOk = true := by
  simp only [case3R80Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue80_1_0, case3PortValue80_1_1, case3PortValue80_1_2, case3PortValue80_1_3, case3PortValue80_1_4, case3PortValue80_1_5, case3PortValue80_1_6, case3PortValue80_1_7]
#print axioms case3PortValues80Part1

theorem case3PortKeys80Part1 : case3R80Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey80_1_0, case3PortKey80_1_1, case3PortKey80_1_2, case3PortKey80_1_3, case3PortKey80_1_4, case3PortKey80_1_5, case3PortKey80_1_6, case3PortKey80_1_7, True.intro⟩
#print axioms case3PortKeys80Part1

private theorem case3PortValue80_2_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry215.2)) && ((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry216.2) && ((sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 80) case3BEntry218.2)))) = true := by decide +kernel

theorem case3PortValue80_2_0 : case3RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue80_2_0_batch).1).1))
#print axioms case3PortValue80_2_0

theorem case3PortKey80_2_0 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey80_2_0

theorem case3PortValue80_2_1 : case3RowOk ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue80_2_0_batch).1).2))
#print axioms case3PortValue80_2_1

theorem case3PortKey80_2_1 : decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey80_2_1

theorem case3PortValue80_2_2 : case3RowOk ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue80_2_0_batch).2).1))
#print axioms case3PortValue80_2_2

theorem case3PortKey80_2_2 : decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey80_2_2

theorem case3PortValue80_2_3 : case3RowOk ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_2_0_batch).2).2).1))
#print axioms case3PortValue80_2_3

theorem case3PortKey80_2_3 : decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey80_2_3

theorem case3PortValue80_2_4 : case3RowOk ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 80 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue80_2_0_batch).2).2).2))
#print axioms case3PortValue80_2_4

theorem case3PortKey80_2_4 : decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey80_2_4

theorem case3PortValues80Part2 : case3R80Part2.all case3RowOk = true := by
  simp only [case3R80Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue80_2_0, case3PortValue80_2_1, case3PortValue80_2_2, case3PortValue80_2_3, case3PortValue80_2_4]
#print axioms case3PortValues80Part2

theorem case3PortKeys80Part2 : case3R80Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey80_2_0, case3PortKey80_2_1, case3PortKey80_2_2, case3PortKey80_2_3, case3PortKey80_2_4, True.intro⟩
#print axioms case3PortKeys80Part2

theorem case3PortValues80 : case3R80.all case3RowOk = true := by
  simp only [case3R80, List.all_append, Bool.true_and, case3PortValues80Part0, case3PortValues80Part1, case3PortValues80Part2]
#print axioms case3PortValues80

theorem case3PortKeys80 : case3R80.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80, List.all_append, Bool.true_and, case3PortKeys80Part0, case3PortKeys80Part1, case3PortKeys80Part2]
#print axioms case3PortKeys80

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue81_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry149.2))) && (((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry210.2)))) = true := by decide +kernel

theorem case3PortValue81_0_0 : case3RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).1).1).1))
#print axioms case3PortValue81_0_0

theorem case3PortKey81_0_0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey81_0_0

theorem case3PortValue81_0_1 : case3RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).1).1).2))
#print axioms case3PortValue81_0_1

theorem case3PortKey81_0_1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey81_0_1

theorem case3PortValue81_0_2 : case3RowOk ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).1).2).1))
#print axioms case3PortValue81_0_2

theorem case3PortKey81_0_2 : decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey81_0_2

theorem case3PortValue81_0_3 : case3RowOk ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).1).2).2))
#print axioms case3PortValue81_0_3

theorem case3PortKey81_0_3 : decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey81_0_3

theorem case3PortValue81_0_4 : case3RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).2).1).1))
#print axioms case3PortValue81_0_4

theorem case3PortKey81_0_4 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey81_0_4

theorem case3PortValue81_0_5 : case3RowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).2).1).2))
#print axioms case3PortValue81_0_5

theorem case3PortKey81_0_5 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey81_0_5

theorem case3PortValue81_0_6 : case3RowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).2).2).1))
#print axioms case3PortValue81_0_6

theorem case3PortKey81_0_6 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey81_0_6

theorem case3PortValue81_0_7 : case3RowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_0_0_batch).2).2).2))
#print axioms case3PortValue81_0_7

theorem case3PortKey81_0_7 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey81_0_7

theorem case3PortValues81Part0 : case3R81Part0.all case3RowOk = true := by
  simp only [case3R81Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue81_0_0, case3PortValue81_0_1, case3PortValue81_0_2, case3PortValue81_0_3, case3PortValue81_0_4, case3PortValue81_0_5, case3PortValue81_0_6, case3PortValue81_0_7]
#print axioms case3PortValues81Part0

theorem case3PortKeys81Part0 : case3R81Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey81_0_0, case3PortKey81_0_1, case3PortKey81_0_2, case3PortKey81_0_3, case3PortKey81_0_4, case3PortKey81_0_5, case3PortKey81_0_6, case3PortKey81_0_7, True.intro⟩
#print axioms case3PortKeys81Part0

private theorem case3PortValue81_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry213.2))) && (((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry215.2)) && ((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry216.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry222.2)))) = true := by decide +kernel

theorem case3PortValue81_1_0 : case3RowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).1).1).1))
#print axioms case3PortValue81_1_0

theorem case3PortKey81_1_0 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey81_1_0

theorem case3PortValue81_1_1 : case3RowOk ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).1).1).2))
#print axioms case3PortValue81_1_1

theorem case3PortKey81_1_1 : decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey81_1_1

theorem case3PortValue81_1_2 : case3RowOk ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).1).2).1))
#print axioms case3PortValue81_1_2

theorem case3PortKey81_1_2 : decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey81_1_2

theorem case3PortValue81_1_3 : case3RowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).1).2).2))
#print axioms case3PortValue81_1_3

theorem case3PortKey81_1_3 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey81_1_3

theorem case3PortValue81_1_4 : case3RowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).2).1).1))
#print axioms case3PortValue81_1_4

theorem case3PortKey81_1_4 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey81_1_4

theorem case3PortValue81_1_5 : case3RowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).2).1).2))
#print axioms case3PortValue81_1_5

theorem case3PortKey81_1_5 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey81_1_5

theorem case3PortValue81_1_6 : case3RowOk ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).2).2).1))
#print axioms case3PortValue81_1_6

theorem case3PortKey81_1_6 : decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey81_1_6

theorem case3PortValue81_1_7 : case3RowOk ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_1_0_batch).2).2).2))
#print axioms case3PortValue81_1_7

theorem case3PortKey81_1_7 : decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey81_1_7

theorem case3PortValues81Part1 : case3R81Part1.all case3RowOk = true := by
  simp only [case3R81Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue81_1_0, case3PortValue81_1_1, case3PortValue81_1_2, case3PortValue81_1_3, case3PortValue81_1_4, case3PortValue81_1_5, case3PortValue81_1_6, case3PortValue81_1_7]
#print axioms case3PortValues81Part1

theorem case3PortKeys81Part1 : case3R81Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey81_1_0, case3PortKey81_1_1, case3PortKey81_1_2, case3PortKey81_1_3, case3PortKey81_1_4, case3PortKey81_1_5, case3PortKey81_1_6, case3PortKey81_1_7, True.intro⟩
#print axioms case3PortKeys81Part1

private theorem case3PortValue81_2_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry218.2)) && ((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry223.2) && ((sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry224.2) && (sparseRow (case3LookupBlock case3BlockCache 81) case3BEntry219.2)))) = true := by decide +kernel

theorem case3PortValue81_2_0 : case3RowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue81_2_0_batch).1).1))
#print axioms case3PortValue81_2_0

theorem case3PortKey81_2_0 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey81_2_0

theorem case3PortValue81_2_1 : case3RowOk ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue81_2_0_batch).1).2))
#print axioms case3PortValue81_2_1

theorem case3PortKey81_2_1 : decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey81_2_1

theorem case3PortValue81_2_2 : case3RowOk ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue81_2_0_batch).2).1))
#print axioms case3PortValue81_2_2

theorem case3PortKey81_2_2 : decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey81_2_2

theorem case3PortValue81_2_3 : case3RowOk ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_2_0_batch).2).2).1))
#print axioms case3PortValue81_2_3

theorem case3PortKey81_2_3 : decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey81_2_3

theorem case3PortValue81_2_4 : case3RowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 81 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue81_2_0_batch).2).2).2))
#print axioms case3PortValue81_2_4

theorem case3PortKey81_2_4 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey81_2_4

theorem case3PortValues81Part2 : case3R81Part2.all case3RowOk = true := by
  simp only [case3R81Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue81_2_0, case3PortValue81_2_1, case3PortValue81_2_2, case3PortValue81_2_3, case3PortValue81_2_4]
#print axioms case3PortValues81Part2

theorem case3PortKeys81Part2 : case3R81Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey81_2_0, case3PortKey81_2_1, case3PortKey81_2_2, case3PortKey81_2_3, case3PortKey81_2_4, True.intro⟩
#print axioms case3PortKeys81Part2

theorem case3PortValues81 : case3R81.all case3RowOk = true := by
  simp only [case3R81, List.all_append, Bool.true_and, case3PortValues81Part0, case3PortValues81Part1, case3PortValues81Part2]
#print axioms case3PortValues81

theorem case3PortKeys81 : case3R81.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81, List.all_append, Bool.true_and, case3PortKeys81Part0, case3PortKeys81Part1, case3PortKeys81Part2]
#print axioms case3PortKeys81

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue82_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry209.2))) && (((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry211.2)) && ((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry212.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry221.2)))) = true := by decide +kernel

theorem case3PortValue82_0_0 : case3RowOk ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).1).1).1))
#print axioms case3PortValue82_0_0

theorem case3PortKey82_0_0 : decide (((82,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey82_0_0

theorem case3PortValue82_0_1 : case3RowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).1).1).2))
#print axioms case3PortValue82_0_1

theorem case3PortKey82_0_1 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey82_0_1

theorem case3PortValue82_0_2 : case3RowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).1).2).1))
#print axioms case3PortValue82_0_2

theorem case3PortKey82_0_2 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey82_0_2

theorem case3PortValue82_0_3 : case3RowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).1).2).2))
#print axioms case3PortValue82_0_3

theorem case3PortKey82_0_3 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey82_0_3

theorem case3PortValue82_0_4 : case3RowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).2).1).1))
#print axioms case3PortValue82_0_4

theorem case3PortKey82_0_4 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey82_0_4

theorem case3PortValue82_0_5 : case3RowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).2).1).2))
#print axioms case3PortValue82_0_5

theorem case3PortKey82_0_5 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey82_0_5

theorem case3PortValue82_0_6 : case3RowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).2).2).1))
#print axioms case3PortValue82_0_6

theorem case3PortKey82_0_6 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey82_0_6

theorem case3PortValue82_0_7 : case3RowOk ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_0_0_batch).2).2).2))
#print axioms case3PortValue82_0_7

theorem case3PortKey82_0_7 : decide (((82,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey82_0_7

theorem case3PortValues82Part0 : case3R82Part0.all case3RowOk = true := by
  simp only [case3R82Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_0_0, case3PortValue82_0_1, case3PortValue82_0_2, case3PortValue82_0_3, case3PortValue82_0_4, case3PortValue82_0_5, case3PortValue82_0_6, case3PortValue82_0_7]
#print axioms case3PortValues82Part0

theorem case3PortKeys82Part0 : case3R82Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_0_0, case3PortKey82_0_1, case3PortKey82_0_2, case3PortKey82_0_3, case3PortKey82_0_4, case3PortKey82_0_5, case3PortKey82_0_6, case3PortKey82_0_7, True.intro⟩
#print axioms case3PortKeys82Part0

private theorem case3PortValue82_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry227.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry213.2)) && ((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry215.2))) && (((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry216.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry222.2)) && ((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry228.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry217.2)))) = true := by decide +kernel

theorem case3PortValue82_1_0 : case3RowOk ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry227 case3PortBLookup227 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).1).1).1))
#print axioms case3PortValue82_1_0

theorem case3PortKey82_1_0 : decide (((82,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey82_1_0

theorem case3PortValue82_1_1 : case3RowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).1).1).2))
#print axioms case3PortValue82_1_1

theorem case3PortKey82_1_1 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey82_1_1

theorem case3PortValue82_1_2 : case3RowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).1).2).1))
#print axioms case3PortValue82_1_2

theorem case3PortKey82_1_2 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey82_1_2

theorem case3PortValue82_1_3 : case3RowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).1).2).2))
#print axioms case3PortValue82_1_3

theorem case3PortKey82_1_3 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey82_1_3

theorem case3PortValue82_1_4 : case3RowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).2).1).1))
#print axioms case3PortValue82_1_4

theorem case3PortKey82_1_4 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey82_1_4

theorem case3PortValue82_1_5 : case3RowOk ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).2).1).2))
#print axioms case3PortValue82_1_5

theorem case3PortKey82_1_5 : decide (((82,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey82_1_5

theorem case3PortValue82_1_6 : case3RowOk ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry228 case3PortBLookup228 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).2).2).1))
#print axioms case3PortValue82_1_6

theorem case3PortKey82_1_6 : decide (((82,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey82_1_6

theorem case3PortValue82_1_7 : case3RowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_1_0_batch).2).2).2))
#print axioms case3PortValue82_1_7

theorem case3PortKey82_1_7 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey82_1_7

theorem case3PortValues82Part1 : case3R82Part1.all case3RowOk = true := by
  simp only [case3R82Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_1_0, case3PortValue82_1_1, case3PortValue82_1_2, case3PortValue82_1_3, case3PortValue82_1_4, case3PortValue82_1_5, case3PortValue82_1_6, case3PortValue82_1_7]
#print axioms case3PortValues82Part1

theorem case3PortKeys82Part1 : case3R82Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_1_0, case3PortKey82_1_1, case3PortKey82_1_2, case3PortKey82_1_3, case3PortKey82_1_4, case3PortKey82_1_5, case3PortKey82_1_6, case3PortKey82_1_7, True.intro⟩
#print axioms case3PortKeys82Part1

private theorem case3PortValue82_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry218.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry223.2)) && ((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry229.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry224.2))) && (((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry230.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry238.2)) && ((sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry239.2) && (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry219.2)))) = true := by decide +kernel

theorem case3PortValue82_2_0 : case3RowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).1).1).1))
#print axioms case3PortValue82_2_0

theorem case3PortKey82_2_0 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey82_2_0

theorem case3PortValue82_2_1 : case3RowOk ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).1).1).2))
#print axioms case3PortValue82_2_1

theorem case3PortKey82_2_1 : decide (((82,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey82_2_1

theorem case3PortValue82_2_2 : case3RowOk ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry229 case3PortBLookup229 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).1).2).1))
#print axioms case3PortValue82_2_2

theorem case3PortKey82_2_2 : decide (((82,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey82_2_2

theorem case3PortValue82_2_3 : case3RowOk ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).1).2).2))
#print axioms case3PortValue82_2_3

theorem case3PortKey82_2_3 : decide (((82,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey82_2_3

theorem case3PortValue82_2_4 : case3RowOk ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry230 case3PortBLookup230 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).2).1).1))
#print axioms case3PortValue82_2_4

theorem case3PortKey82_2_4 : decide (((82,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey82_2_4

theorem case3PortValue82_2_5 : case3RowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).2).1).2))
#print axioms case3PortValue82_2_5

theorem case3PortKey82_2_5 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey82_2_5

theorem case3PortValue82_2_6 : case3RowOk ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry239 case3PortBLookup239 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).2).2).1))
#print axioms case3PortValue82_2_6

theorem case3PortKey82_2_6 : decide (((82,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey82_2_6

theorem case3PortValue82_2_7 : case3RowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue82_2_0_batch).2).2).2))
#print axioms case3PortValue82_2_7

theorem case3PortKey82_2_7 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey82_2_7

theorem case3PortValues82Part2 : case3R82Part2.all case3RowOk = true := by
  simp only [case3R82Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_2_0, case3PortValue82_2_1, case3PortValue82_2_2, case3PortValue82_2_3, case3PortValue82_2_4, case3PortValue82_2_5, case3PortValue82_2_6, case3PortValue82_2_7]
#print axioms case3PortValues82Part2

theorem case3PortKeys82Part2 : case3R82Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_2_0, case3PortKey82_2_1, case3PortKey82_2_2, case3PortKey82_2_3, case3PortKey82_2_4, case3PortKey82_2_5, case3PortKey82_2_6, case3PortKey82_2_7, True.intro⟩
#print axioms case3PortKeys82Part2

private theorem case3PortValue82_3_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 82) case3BEntry220.2) = true := by decide +kernel

theorem case3PortValue82_3_0 : case3RowOk ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 82 case3BEntry220 case3PortBLookup220 (decide_eq_true (sparseRow_zero case3PortValue82_3_0_batch))
#print axioms case3PortValue82_3_0

theorem case3PortKey82_3_0 : decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey82_3_0

theorem case3PortValues82Part3 : case3R82Part3.all case3RowOk = true := by
  simp only [case3R82Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_3_0]
#print axioms case3PortValues82Part3

theorem case3PortKeys82Part3 : case3R82Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_3_0, True.intro⟩
#print axioms case3PortKeys82Part3

theorem case3PortValues82 : case3R82.all case3RowOk = true := by
  simp only [case3R82, List.all_append, Bool.true_and, case3PortValues82Part0, case3PortValues82Part1, case3PortValues82Part2, case3PortValues82Part3]
#print axioms case3PortValues82

theorem case3PortKeys82 : case3R82.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82, List.all_append, Bool.true_and, case3PortKeys82Part0, case3PortKeys82Part1, case3PortKeys82Part2, case3PortKeys82Part3]
#print axioms case3PortKeys82

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue83_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry227.2)))) = true := by decide +kernel

theorem case3PortValue83_0_0 : case3RowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).1).1).1))
#print axioms case3PortValue83_0_0

theorem case3PortKey83_0_0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey83_0_0

theorem case3PortValue83_0_1 : case3RowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).1).1).2))
#print axioms case3PortValue83_0_1

theorem case3PortKey83_0_1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey83_0_1

theorem case3PortValue83_0_2 : case3RowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).1).2).1))
#print axioms case3PortValue83_0_2

theorem case3PortKey83_0_2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey83_0_2

theorem case3PortValue83_0_3 : case3RowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).1).2).2))
#print axioms case3PortValue83_0_3

theorem case3PortKey83_0_3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey83_0_3

theorem case3PortValue83_0_4 : case3RowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).2).1).1))
#print axioms case3PortValue83_0_4

theorem case3PortKey83_0_4 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey83_0_4

theorem case3PortValue83_0_5 : case3RowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).2).1).2))
#print axioms case3PortValue83_0_5

theorem case3PortKey83_0_5 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey83_0_5

theorem case3PortValue83_0_6 : case3RowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).2).2).1))
#print axioms case3PortValue83_0_6

theorem case3PortKey83_0_6 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey83_0_6

theorem case3PortValue83_0_7 : case3RowOk ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry227 case3PortBLookup227 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_0_0_batch).2).2).2))
#print axioms case3PortValue83_0_7

theorem case3PortKey83_0_7 : decide (((83,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey83_0_7

theorem case3PortValues83Part0 : case3R83Part0.all case3RowOk = true := by
  simp only [case3R83Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_0_0, case3PortValue83_0_1, case3PortValue83_0_2, case3PortValue83_0_3, case3PortValue83_0_4, case3PortValue83_0_5, case3PortValue83_0_6, case3PortValue83_0_7]
#print axioms case3PortValues83Part0

theorem case3PortKeys83Part0 : case3R83Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_0_0, case3PortKey83_0_1, case3PortKey83_0_2, case3PortKey83_0_3, case3PortKey83_0_4, case3PortKey83_0_5, case3PortKey83_0_6, case3PortKey83_0_7, True.intro⟩
#print axioms case3PortKeys83Part0

private theorem case3PortValue83_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry233.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry213.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry215.2))) && (((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry216.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry222.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry228.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry234.2)))) = true := by decide +kernel

theorem case3PortValue83_1_0 : case3RowOk ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry233 case3PortBLookup233 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).1).1).1))
#print axioms case3PortValue83_1_0

theorem case3PortKey83_1_0 : decide (((83,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem233)
#print axioms case3PortKey83_1_0

theorem case3PortValue83_1_1 : case3RowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).1).1).2))
#print axioms case3PortValue83_1_1

theorem case3PortKey83_1_1 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey83_1_1

theorem case3PortValue83_1_2 : case3RowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).1).2).1))
#print axioms case3PortValue83_1_2

theorem case3PortKey83_1_2 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey83_1_2

theorem case3PortValue83_1_3 : case3RowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).1).2).2))
#print axioms case3PortValue83_1_3

theorem case3PortKey83_1_3 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey83_1_3

theorem case3PortValue83_1_4 : case3RowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).2).1).1))
#print axioms case3PortValue83_1_4

theorem case3PortKey83_1_4 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey83_1_4

theorem case3PortValue83_1_5 : case3RowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).2).1).2))
#print axioms case3PortValue83_1_5

theorem case3PortKey83_1_5 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey83_1_5

theorem case3PortValue83_1_6 : case3RowOk ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry228 case3PortBLookup228 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).2).2).1))
#print axioms case3PortValue83_1_6

theorem case3PortKey83_1_6 : decide (((83,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey83_1_6

theorem case3PortValue83_1_7 : case3RowOk ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry234 case3PortBLookup234 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_1_0_batch).2).2).2))
#print axioms case3PortValue83_1_7

theorem case3PortKey83_1_7 : decide (((83,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem234)
#print axioms case3PortKey83_1_7

theorem case3PortValues83Part1 : case3R83Part1.all case3RowOk = true := by
  simp only [case3R83Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_1_0, case3PortValue83_1_1, case3PortValue83_1_2, case3PortValue83_1_3, case3PortValue83_1_4, case3PortValue83_1_5, case3PortValue83_1_6, case3PortValue83_1_7]
#print axioms case3PortValues83Part1

theorem case3PortKeys83Part1 : case3R83Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_1_0, case3PortKey83_1_1, case3PortKey83_1_2, case3PortKey83_1_3, case3PortKey83_1_4, case3PortKey83_1_5, case3PortKey83_1_6, case3PortKey83_1_7, True.intro⟩
#print axioms case3PortKeys83Part1

private theorem case3PortValue83_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry218.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry229.2))) && (((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry235.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry224.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry230.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry236.2)))) = true := by decide +kernel

theorem case3PortValue83_2_0 : case3RowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).1).1).1))
#print axioms case3PortValue83_2_0

theorem case3PortKey83_2_0 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey83_2_0

theorem case3PortValue83_2_1 : case3RowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).1).1).2))
#print axioms case3PortValue83_2_1

theorem case3PortKey83_2_1 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey83_2_1

theorem case3PortValue83_2_2 : case3RowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).1).2).1))
#print axioms case3PortValue83_2_2

theorem case3PortKey83_2_2 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey83_2_2

theorem case3PortValue83_2_3 : case3RowOk ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry229 case3PortBLookup229 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).1).2).2))
#print axioms case3PortValue83_2_3

theorem case3PortKey83_2_3 : decide (((83,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey83_2_3

theorem case3PortValue83_2_4 : case3RowOk ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry235 case3PortBLookup235 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).2).1).1))
#print axioms case3PortValue83_2_4

theorem case3PortKey83_2_4 : decide (((83,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem235)
#print axioms case3PortKey83_2_4

theorem case3PortValue83_2_5 : case3RowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).2).1).2))
#print axioms case3PortValue83_2_5

theorem case3PortKey83_2_5 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey83_2_5

theorem case3PortValue83_2_6 : case3RowOk ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry230 case3PortBLookup230 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).2).2).1))
#print axioms case3PortValue83_2_6

theorem case3PortKey83_2_6 : decide (((83,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey83_2_6

theorem case3PortValue83_2_7 : case3RowOk ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry236 case3PortBLookup236 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_2_0_batch).2).2).2))
#print axioms case3PortValue83_2_7

theorem case3PortKey83_2_7 : decide (((83,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem236)
#print axioms case3PortKey83_2_7

theorem case3PortValues83Part2 : case3R83Part2.all case3RowOk = true := by
  simp only [case3R83Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_2_0, case3PortValue83_2_1, case3PortValue83_2_2, case3PortValue83_2_3, case3PortValue83_2_4, case3PortValue83_2_5, case3PortValue83_2_6, case3PortValue83_2_7]
#print axioms case3PortValues83Part2

theorem case3PortKeys83Part2 : case3R83Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_2_0, case3PortKey83_2_1, case3PortKey83_2_2, case3PortKey83_2_3, case3PortKey83_2_4, case3PortKey83_2_5, case3PortKey83_2_6, case3PortKey83_2_7, True.intro⟩
#print axioms case3PortKeys83Part2

private theorem case3PortValue83_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry237.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry238.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry239.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry249.2))) && (((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry250.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry251.2)) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry252.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry219.2)))) = true := by decide +kernel

theorem case3PortValue83_3_0 : case3RowOk ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry237 case3PortBLookup237 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).1).1).1))
#print axioms case3PortValue83_3_0

theorem case3PortKey83_3_0 : decide (((83,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem237)
#print axioms case3PortKey83_3_0

theorem case3PortValue83_3_1 : case3RowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).1).1).2))
#print axioms case3PortValue83_3_1

theorem case3PortKey83_3_1 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey83_3_1

theorem case3PortValue83_3_2 : case3RowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry239 case3PortBLookup239 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).1).2).1))
#print axioms case3PortValue83_3_2

theorem case3PortKey83_3_2 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey83_3_2

theorem case3PortValue83_3_3 : case3RowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry249 case3PortBLookup249 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).1).2).2))
#print axioms case3PortValue83_3_3

theorem case3PortKey83_3_3 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem249)
#print axioms case3PortKey83_3_3

theorem case3PortValue83_3_4 : case3RowOk ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry250 case3PortBLookup250 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).2).1).1))
#print axioms case3PortValue83_3_4

theorem case3PortKey83_3_4 : decide (((83,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem250)
#print axioms case3PortKey83_3_4

theorem case3PortValue83_3_5 : case3RowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry251 case3PortBLookup251 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).2).1).2))
#print axioms case3PortValue83_3_5

theorem case3PortKey83_3_5 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem251)
#print axioms case3PortKey83_3_5

theorem case3PortValue83_3_6 : case3RowOk ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry252 case3PortBLookup252 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).2).2).1))
#print axioms case3PortValue83_3_6

theorem case3PortKey83_3_6 : decide (((83,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem252)
#print axioms case3PortKey83_3_6

theorem case3PortValue83_3_7 : case3RowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue83_3_0_batch).2).2).2))
#print axioms case3PortValue83_3_7

theorem case3PortKey83_3_7 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey83_3_7

theorem case3PortValues83Part3 : case3R83Part3.all case3RowOk = true := by
  simp only [case3R83Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_3_0, case3PortValue83_3_1, case3PortValue83_3_2, case3PortValue83_3_3, case3PortValue83_3_4, case3PortValue83_3_5, case3PortValue83_3_6, case3PortValue83_3_7]
#print axioms case3PortValues83Part3

theorem case3PortKeys83Part3 : case3R83Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_3_0, case3PortKey83_3_1, case3PortKey83_3_2, case3PortKey83_3_3, case3PortKey83_3_4, case3PortKey83_3_5, case3PortKey83_3_6, case3PortKey83_3_7, True.intro⟩
#print axioms case3PortKeys83Part3

private theorem case3PortValue83_4_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry220.2) && ((sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry225.2) && (sparseRow (case3LookupBlock case3BlockCache 83) case3BEntry226.2))) = true := by decide +kernel

theorem case3PortValue83_4_0 : case3RowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry220 case3PortBLookup220 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue83_4_0_batch).1))
#print axioms case3PortValue83_4_0

theorem case3PortKey83_4_0 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey83_4_0

theorem case3PortValue83_4_1 : case3RowOk ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry225 case3PortBLookup225 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue83_4_0_batch).2).1))
#print axioms case3PortValue83_4_1

theorem case3PortKey83_4_1 : decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey83_4_1

theorem case3PortValue83_4_2 : case3RowOk ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 83 case3BEntry226 case3PortBLookup226 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue83_4_0_batch).2).2))
#print axioms case3PortValue83_4_2

theorem case3PortKey83_4_2 : decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey83_4_2

theorem case3PortValues83Part4 : case3R83Part4.all case3RowOk = true := by
  simp only [case3R83Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_4_0, case3PortValue83_4_1, case3PortValue83_4_2]
#print axioms case3PortValues83Part4

theorem case3PortKeys83Part4 : case3R83Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_4_0, case3PortKey83_4_1, case3PortKey83_4_2, True.intro⟩
#print axioms case3PortKeys83Part4

theorem case3PortValues83 : case3R83.all case3RowOk = true := by
  simp only [case3R83, List.all_append, Bool.true_and, case3PortValues83Part0, case3PortValues83Part1, case3PortValues83Part2, case3PortValues83Part3, case3PortValues83Part4]
#print axioms case3PortValues83

theorem case3PortKeys83 : case3R83.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83, List.all_append, Bool.true_and, case3PortKeys83Part0, case3PortKeys83Part1, case3PortKeys83Part2, case3PortKeys83Part3, case3PortKeys83Part4]
#print axioms case3PortKeys83

end Conjectures.Erdos.P931.FourThree
