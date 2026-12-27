module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue72_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry144.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry145.2)))) = true := by decide +kernel

theorem case3PortValue72_0_0 : case3RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).1).1).1))
#print axioms case3PortValue72_0_0

theorem case3PortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey72_0_0

theorem case3PortValue72_0_1 : case3RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).1).1).2))
#print axioms case3PortValue72_0_1

theorem case3PortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey72_0_1

theorem case3PortValue72_0_2 : case3RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).1).2).1))
#print axioms case3PortValue72_0_2

theorem case3PortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey72_0_2

theorem case3PortValue72_0_3 : case3RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).1).2).2))
#print axioms case3PortValue72_0_3

theorem case3PortKey72_0_3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey72_0_3

theorem case3PortValue72_0_4 : case3RowOk ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).2).1).1))
#print axioms case3PortValue72_0_4

theorem case3PortKey72_0_4 : decide (((72,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey72_0_4

theorem case3PortValue72_0_5 : case3RowOk ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).2).1).2))
#print axioms case3PortValue72_0_5

theorem case3PortKey72_0_5 : decide (((72,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey72_0_5

theorem case3PortValue72_0_6 : case3RowOk ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry144 case3PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).2).2).1))
#print axioms case3PortValue72_0_6

theorem case3PortKey72_0_6 : decide (((72,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey72_0_6

theorem case3PortValue72_0_7 : case3RowOk ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry145 case3PortBLookup145 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_0_0_batch).2).2).2))
#print axioms case3PortValue72_0_7

theorem case3PortKey72_0_7 : decide (((72,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey72_0_7

theorem case3PortValues72Part0 : case3R72Part0.all case3RowOk = true := by
  simp only [case3R72Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_0_0, case3PortValue72_0_1, case3PortValue72_0_2, case3PortValue72_0_3, case3PortValue72_0_4, case3PortValue72_0_5, case3PortValue72_0_6, case3PortValue72_0_7]
#print axioms case3PortValues72Part0

theorem case3PortKeys72Part0 : case3R72Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_0_0, case3PortKey72_0_1, case3PortKey72_0_2, case3PortKey72_0_3, case3PortKey72_0_4, case3PortKey72_0_5, case3PortKey72_0_6, case3PortKey72_0_7, True.intro⟩
#print axioms case3PortKeys72Part0

private theorem case3PortValue72_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry146.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry147.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry150.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry151.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry152.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry153.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry154.2)))) = true := by decide +kernel

theorem case3PortValue72_1_0 : case3RowOk ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry146 case3PortBLookup146 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).1).1).1))
#print axioms case3PortValue72_1_0

theorem case3PortKey72_1_0 : decide (((72,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem146)
#print axioms case3PortKey72_1_0

theorem case3PortValue72_1_1 : case3RowOk ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry147 case3PortBLookup147 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).1).1).2))
#print axioms case3PortValue72_1_1

theorem case3PortKey72_1_1 : decide (((72,⟨3,0,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem147)
#print axioms case3PortKey72_1_1

theorem case3PortValue72_1_2 : case3RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).1).2).1))
#print axioms case3PortValue72_1_2

theorem case3PortKey72_1_2 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey72_1_2

theorem case3PortValue72_1_3 : case3RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).1).2).2))
#print axioms case3PortValue72_1_3

theorem case3PortKey72_1_3 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey72_1_3

theorem case3PortValue72_1_4 : case3RowOk ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).2).1).1))
#print axioms case3PortValue72_1_4

theorem case3PortKey72_1_4 : decide (((72,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey72_1_4

theorem case3PortValue72_1_5 : case3RowOk ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).2).1).2))
#print axioms case3PortValue72_1_5

theorem case3PortKey72_1_5 : decide (((72,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey72_1_5

theorem case3PortValue72_1_6 : case3RowOk ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry153 case3PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).2).2).1))
#print axioms case3PortValue72_1_6

theorem case3PortKey72_1_6 : decide (((72,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey72_1_6

theorem case3PortValue72_1_7 : case3RowOk ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry154 case3PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_1_0_batch).2).2).2))
#print axioms case3PortValue72_1_7

theorem case3PortKey72_1_7 : decide (((72,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey72_1_7

theorem case3PortValues72Part1 : case3R72Part1.all case3RowOk = true := by
  simp only [case3R72Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_1_0, case3PortValue72_1_1, case3PortValue72_1_2, case3PortValue72_1_3, case3PortValue72_1_4, case3PortValue72_1_5, case3PortValue72_1_6, case3PortValue72_1_7]
#print axioms case3PortValues72Part1

theorem case3PortKeys72Part1 : case3R72Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_1_0, case3PortKey72_1_1, case3PortKey72_1_2, case3PortKey72_1_3, case3PortKey72_1_4, case3PortKey72_1_5, case3PortKey72_1_6, case3PortKey72_1_7, True.intro⟩
#print axioms case3PortKeys72Part1

private theorem case3PortValue72_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry155.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry156.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry159.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry160.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry161.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry162.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry163.2)))) = true := by decide +kernel

theorem case3PortValue72_2_0 : case3RowOk ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry155 case3PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).1).1).1))
#print axioms case3PortValue72_2_0

theorem case3PortKey72_2_0 : decide (((72,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem155)
#print axioms case3PortKey72_2_0

theorem case3PortValue72_2_1 : case3RowOk ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry156 case3PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).1).1).2))
#print axioms case3PortValue72_2_1

theorem case3PortKey72_2_1 : decide (((72,⟨3,0,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem156)
#print axioms case3PortKey72_2_1

theorem case3PortValue72_2_2 : case3RowOk ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).1).2).1))
#print axioms case3PortValue72_2_2

theorem case3PortKey72_2_2 : decide (((72,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey72_2_2

theorem case3PortValue72_2_3 : case3RowOk ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).1).2).2))
#print axioms case3PortValue72_2_3

theorem case3PortKey72_2_3 : decide (((72,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey72_2_3

theorem case3PortValue72_2_4 : case3RowOk ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry160 case3PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).2).1).1))
#print axioms case3PortValue72_2_4

theorem case3PortKey72_2_4 : decide (((72,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey72_2_4

theorem case3PortValue72_2_5 : case3RowOk ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry161 case3PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).2).1).2))
#print axioms case3PortValue72_2_5

theorem case3PortKey72_2_5 : decide (((72,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey72_2_5

theorem case3PortValue72_2_6 : case3RowOk ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry162 case3PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).2).2).1))
#print axioms case3PortValue72_2_6

theorem case3PortKey72_2_6 : decide (((72,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem162)
#print axioms case3PortKey72_2_6

theorem case3PortValue72_2_7 : case3RowOk ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry163 case3PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_2_0_batch).2).2).2))
#print axioms case3PortValue72_2_7

theorem case3PortKey72_2_7 : decide (((72,⟨3,0,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem163)
#print axioms case3PortKey72_2_7

theorem case3PortValues72Part2 : case3R72Part2.all case3RowOk = true := by
  simp only [case3R72Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_2_0, case3PortValue72_2_1, case3PortValue72_2_2, case3PortValue72_2_3, case3PortValue72_2_4, case3PortValue72_2_5, case3PortValue72_2_6, case3PortValue72_2_7]
#print axioms case3PortValues72Part2

theorem case3PortKeys72Part2 : case3R72Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_2_0, case3PortKey72_2_1, case3PortKey72_2_2, case3PortKey72_2_3, case3PortKey72_2_4, case3PortKey72_2_5, case3PortKey72_2_6, case3PortKey72_2_7, True.intro⟩
#print axioms case3PortKeys72Part2

private theorem case3PortValue72_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry165.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry166.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry167.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry168.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry170.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry171.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry174.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry175.2)))) = true := by decide +kernel

theorem case3PortValue72_3_0 : case3RowOk ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry165 case3PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).1).1).1))
#print axioms case3PortValue72_3_0

theorem case3PortKey72_3_0 : decide (((72,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey72_3_0

theorem case3PortValue72_3_1 : case3RowOk ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry166 case3PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).1).1).2))
#print axioms case3PortValue72_3_1

theorem case3PortKey72_3_1 : decide (((72,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey72_3_1

theorem case3PortValue72_3_2 : case3RowOk ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry167 case3PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).1).2).1))
#print axioms case3PortValue72_3_2

theorem case3PortKey72_3_2 : decide (((72,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem167)
#print axioms case3PortKey72_3_2

theorem case3PortValue72_3_3 : case3RowOk ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry168 case3PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).1).2).2))
#print axioms case3PortValue72_3_3

theorem case3PortKey72_3_3 : decide (((72,⟨3,0,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem168)
#print axioms case3PortKey72_3_3

theorem case3PortValue72_3_4 : case3RowOk ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry170 case3PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).2).1).1))
#print axioms case3PortValue72_3_4

theorem case3PortKey72_3_4 : decide (((72,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem170)
#print axioms case3PortKey72_3_4

theorem case3PortValue72_3_5 : case3RowOk ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry171 case3PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).2).1).2))
#print axioms case3PortValue72_3_5

theorem case3PortKey72_3_5 : decide (((72,⟨3,0,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem171)
#print axioms case3PortKey72_3_5

theorem case3PortValue72_3_6 : case3RowOk ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry174 case3PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).2).2).1))
#print axioms case3PortValue72_3_6

theorem case3PortKey72_3_6 : decide (((72,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey72_3_6

theorem case3PortValue72_3_7 : case3RowOk ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry175 case3PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_3_0_batch).2).2).2))
#print axioms case3PortValue72_3_7

theorem case3PortKey72_3_7 : decide (((72,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey72_3_7

theorem case3PortValues72Part3 : case3R72Part3.all case3RowOk = true := by
  simp only [case3R72Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_3_0, case3PortValue72_3_1, case3PortValue72_3_2, case3PortValue72_3_3, case3PortValue72_3_4, case3PortValue72_3_5, case3PortValue72_3_6, case3PortValue72_3_7]
#print axioms case3PortValues72Part3

theorem case3PortKeys72Part3 : case3R72Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_3_0, case3PortKey72_3_1, case3PortKey72_3_2, case3PortKey72_3_3, case3PortKey72_3_4, case3PortKey72_3_5, case3PortKey72_3_6, case3PortKey72_3_7, True.intro⟩
#print axioms case3PortKeys72Part3

private theorem case3PortValue72_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry176.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry177.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry178.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry180.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry181.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry182.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry184.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry187.2)))) = true := by decide +kernel

theorem case3PortValue72_4_0 : case3RowOk ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry176 case3PortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).1).1).1))
#print axioms case3PortValue72_4_0

theorem case3PortKey72_4_0 : decide (((72,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem176)
#print axioms case3PortKey72_4_0

theorem case3PortValue72_4_1 : case3RowOk ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry177 case3PortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).1).1).2))
#print axioms case3PortValue72_4_1

theorem case3PortKey72_4_1 : decide (((72,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem177)
#print axioms case3PortKey72_4_1

theorem case3PortValue72_4_2 : case3RowOk ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry178 case3PortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).1).2).1))
#print axioms case3PortValue72_4_2

theorem case3PortKey72_4_2 : decide (((72,⟨3,0,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem178)
#print axioms case3PortKey72_4_2

theorem case3PortValue72_4_3 : case3RowOk ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry180 case3PortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).1).2).2))
#print axioms case3PortValue72_4_3

theorem case3PortKey72_4_3 : decide (((72,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem180)
#print axioms case3PortKey72_4_3

theorem case3PortValue72_4_4 : case3RowOk ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry181 case3PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).2).1).1))
#print axioms case3PortValue72_4_4

theorem case3PortKey72_4_4 : decide (((72,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem181)
#print axioms case3PortKey72_4_4

theorem case3PortValue72_4_5 : case3RowOk ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry182 case3PortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).2).1).2))
#print axioms case3PortValue72_4_5

theorem case3PortKey72_4_5 : decide (((72,⟨3,0,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem182)
#print axioms case3PortKey72_4_5

theorem case3PortValue72_4_6 : case3RowOk ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry184 case3PortBLookup184 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).2).2).1))
#print axioms case3PortValue72_4_6

theorem case3PortKey72_4_6 : decide (((72,⟨3,0,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem184)
#print axioms case3PortKey72_4_6

theorem case3PortValue72_4_7 : case3RowOk ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry187 case3PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_4_0_batch).2).2).2))
#print axioms case3PortValue72_4_7

theorem case3PortKey72_4_7 : decide (((72,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey72_4_7

theorem case3PortValues72Part4 : case3R72Part4.all case3RowOk = true := by
  simp only [case3R72Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_4_0, case3PortValue72_4_1, case3PortValue72_4_2, case3PortValue72_4_3, case3PortValue72_4_4, case3PortValue72_4_5, case3PortValue72_4_6, case3PortValue72_4_7]
#print axioms case3PortValues72Part4

theorem case3PortKeys72Part4 : case3R72Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_4_0, case3PortKey72_4_1, case3PortKey72_4_2, case3PortKey72_4_3, case3PortKey72_4_4, case3PortKey72_4_5, case3PortKey72_4_6, case3PortKey72_4_7, True.intro⟩
#print axioms case3PortKeys72Part4

private theorem case3PortValue72_5_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry188.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry189.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry190.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry191.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry194.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry195.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry196.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry199.2)))) = true := by decide +kernel

theorem case3PortValue72_5_0 : case3RowOk ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry188 case3PortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).1).1).1))
#print axioms case3PortValue72_5_0

theorem case3PortKey72_5_0 : decide (((72,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem188)
#print axioms case3PortKey72_5_0

theorem case3PortValue72_5_1 : case3RowOk ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry189 case3PortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).1).1).2))
#print axioms case3PortValue72_5_1

theorem case3PortKey72_5_1 : decide (((72,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem189)
#print axioms case3PortKey72_5_1

theorem case3PortValue72_5_2 : case3RowOk ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry190 case3PortBLookup190 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).1).2).1))
#print axioms case3PortValue72_5_2

theorem case3PortKey72_5_2 : decide (((72,⟨3,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem190)
#print axioms case3PortKey72_5_2

theorem case3PortValue72_5_3 : case3RowOk ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry191 case3PortBLookup191 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).1).2).2))
#print axioms case3PortValue72_5_3

theorem case3PortKey72_5_3 : decide (((72,⟨3,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem191)
#print axioms case3PortKey72_5_3

theorem case3PortValue72_5_4 : case3RowOk ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry194 case3PortBLookup194 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).2).1).1))
#print axioms case3PortValue72_5_4

theorem case3PortKey72_5_4 : decide (((72,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem194)
#print axioms case3PortKey72_5_4

theorem case3PortValue72_5_5 : case3RowOk ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry195 case3PortBLookup195 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).2).1).2))
#print axioms case3PortValue72_5_5

theorem case3PortKey72_5_5 : decide (((72,⟨3,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem195)
#print axioms case3PortKey72_5_5

theorem case3PortValue72_5_6 : case3RowOk ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry196 case3PortBLookup196 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).2).2).1))
#print axioms case3PortValue72_5_6

theorem case3PortKey72_5_6 : decide (((72,⟨3,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem196)
#print axioms case3PortKey72_5_6

theorem case3PortValue72_5_7 : case3RowOk ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry199 case3PortBLookup199 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_5_0_batch).2).2).2))
#print axioms case3PortValue72_5_7

theorem case3PortKey72_5_7 : decide (((72,⟨3,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem199)
#print axioms case3PortKey72_5_7

theorem case3PortValues72Part5 : case3R72Part5.all case3RowOk = true := by
  simp only [case3R72Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_5_0, case3PortValue72_5_1, case3PortValue72_5_2, case3PortValue72_5_3, case3PortValue72_5_4, case3PortValue72_5_5, case3PortValue72_5_6, case3PortValue72_5_7]
#print axioms case3PortValues72Part5

theorem case3PortKeys72Part5 : case3R72Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_5_0, case3PortKey72_5_1, case3PortKey72_5_2, case3PortKey72_5_3, case3PortKey72_5_4, case3PortKey72_5_5, case3PortKey72_5_6, case3PortKey72_5_7, True.intro⟩
#print axioms case3PortKeys72Part5

private theorem case3PortValue72_6_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry213.2)) && ((sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry215.2)))) = true := by decide +kernel

theorem case3PortValue72_6_0 : case3RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).1).1).1))
#print axioms case3PortValue72_6_0

theorem case3PortKey72_6_0 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey72_6_0

theorem case3PortValue72_6_1 : case3RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).1).1).2))
#print axioms case3PortValue72_6_1

theorem case3PortKey72_6_1 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey72_6_1

theorem case3PortValue72_6_2 : case3RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).1).2).1))
#print axioms case3PortValue72_6_2

theorem case3PortKey72_6_2 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey72_6_2

theorem case3PortValue72_6_3 : case3RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).1).2).2))
#print axioms case3PortValue72_6_3

theorem case3PortKey72_6_3 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey72_6_3

theorem case3PortValue72_6_4 : case3RowOk ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).2).1).1))
#print axioms case3PortValue72_6_4

theorem case3PortKey72_6_4 : decide (((72,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey72_6_4

theorem case3PortValue72_6_5 : case3RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).2).1).2))
#print axioms case3PortValue72_6_5

theorem case3PortKey72_6_5 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey72_6_5

theorem case3PortValue72_6_6 : case3RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).2).2).1))
#print axioms case3PortValue72_6_6

theorem case3PortKey72_6_6 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey72_6_6

theorem case3PortValue72_6_7 : case3RowOk ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue72_6_0_batch).2).2).2))
#print axioms case3PortValue72_6_7

theorem case3PortKey72_6_7 : decide (((72,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey72_6_7

theorem case3PortValues72Part6 : case3R72Part6.all case3RowOk = true := by
  simp only [case3R72Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_6_0, case3PortValue72_6_1, case3PortValue72_6_2, case3PortValue72_6_3, case3PortValue72_6_4, case3PortValue72_6_5, case3PortValue72_6_6, case3PortValue72_6_7]
#print axioms case3PortValues72Part6

theorem case3PortKeys72Part6 : case3R72Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_6_0, case3PortKey72_6_1, case3PortKey72_6_2, case3PortKey72_6_3, case3PortKey72_6_4, case3PortKey72_6_5, case3PortKey72_6_6, case3PortKey72_6_7, True.intro⟩
#print axioms case3PortKeys72Part6

private theorem case3PortValue72_7_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 72) case3BEntry217.2) = true := by decide +kernel

theorem case3PortValue72_7_0 : case3RowOk ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 72 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero case3PortValue72_7_0_batch))
#print axioms case3PortValue72_7_0

theorem case3PortKey72_7_0 : decide (((72,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey72_7_0

theorem case3PortValues72Part7 : case3R72Part7.all case3RowOk = true := by
  simp only [case3R72Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue72_7_0]
#print axioms case3PortValues72Part7

theorem case3PortKeys72Part7 : case3R72Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey72_7_0, True.intro⟩
#print axioms case3PortKeys72Part7

theorem case3PortValues72 : case3R72.all case3RowOk = true := by
  simp only [case3R72, List.all_append, Bool.true_and, case3PortValues72Part0, case3PortValues72Part1, case3PortValues72Part2, case3PortValues72Part3, case3PortValues72Part4, case3PortValues72Part5, case3PortValues72Part6, case3PortValues72Part7]
#print axioms case3PortValues72

theorem case3PortKeys72 : case3R72.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R72, List.all_append, Bool.true_and, case3PortKeys72Part0, case3PortKeys72Part1, case3PortKeys72Part2, case3PortKeys72Part3, case3PortKeys72Part4, case3PortKeys72Part5, case3PortKeys72Part6, case3PortKeys72Part7]
#print axioms case3PortKeys72

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue73_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry144.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry145.2)))) = true := by decide +kernel

theorem case3PortValue73_0_0 : case3RowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).1).1).1))
#print axioms case3PortValue73_0_0

theorem case3PortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey73_0_0

theorem case3PortValue73_0_1 : case3RowOk ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).1).1).2))
#print axioms case3PortValue73_0_1

theorem case3PortKey73_0_1 : decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey73_0_1

theorem case3PortValue73_0_2 : case3RowOk ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).1).2).1))
#print axioms case3PortValue73_0_2

theorem case3PortKey73_0_2 : decide (((73,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey73_0_2

theorem case3PortValue73_0_3 : case3RowOk ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).1).2).2))
#print axioms case3PortValue73_0_3

theorem case3PortKey73_0_3 : decide (((73,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey73_0_3

theorem case3PortValue73_0_4 : case3RowOk ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).2).1).1))
#print axioms case3PortValue73_0_4

theorem case3PortKey73_0_4 : decide (((73,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey73_0_4

theorem case3PortValue73_0_5 : case3RowOk ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).2).1).2))
#print axioms case3PortValue73_0_5

theorem case3PortKey73_0_5 : decide (((73,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey73_0_5

theorem case3PortValue73_0_6 : case3RowOk ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry144 case3PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).2).2).1))
#print axioms case3PortValue73_0_6

theorem case3PortKey73_0_6 : decide (((73,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey73_0_6

theorem case3PortValue73_0_7 : case3RowOk ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry145 case3PortBLookup145 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_0_0_batch).2).2).2))
#print axioms case3PortValue73_0_7

theorem case3PortKey73_0_7 : decide (((73,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey73_0_7

theorem case3PortValues73Part0 : case3R73Part0.all case3RowOk = true := by
  simp only [case3R73Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_0_0, case3PortValue73_0_1, case3PortValue73_0_2, case3PortValue73_0_3, case3PortValue73_0_4, case3PortValue73_0_5, case3PortValue73_0_6, case3PortValue73_0_7]
#print axioms case3PortValues73Part0

theorem case3PortKeys73Part0 : case3R73Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_0_0, case3PortKey73_0_1, case3PortKey73_0_2, case3PortKey73_0_3, case3PortKey73_0_4, case3PortKey73_0_5, case3PortKey73_0_6, case3PortKey73_0_7, True.intro⟩
#print axioms case3PortKeys73Part0

private theorem case3PortValue73_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry150.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry151.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry152.2))) && (((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry153.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry154.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry159.2)))) = true := by decide +kernel

theorem case3PortValue73_1_0 : case3RowOk ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).1).1).1))
#print axioms case3PortValue73_1_0

theorem case3PortKey73_1_0 : decide (((73,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey73_1_0

theorem case3PortValue73_1_1 : case3RowOk ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).1).1).2))
#print axioms case3PortValue73_1_1

theorem case3PortKey73_1_1 : decide (((73,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey73_1_1

theorem case3PortValue73_1_2 : case3RowOk ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).1).2).1))
#print axioms case3PortValue73_1_2

theorem case3PortKey73_1_2 : decide (((73,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey73_1_2

theorem case3PortValue73_1_3 : case3RowOk ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).1).2).2))
#print axioms case3PortValue73_1_3

theorem case3PortKey73_1_3 : decide (((73,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey73_1_3

theorem case3PortValue73_1_4 : case3RowOk ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry153 case3PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).2).1).1))
#print axioms case3PortValue73_1_4

theorem case3PortKey73_1_4 : decide (((73,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey73_1_4

theorem case3PortValue73_1_5 : case3RowOk ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry154 case3PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).2).1).2))
#print axioms case3PortValue73_1_5

theorem case3PortKey73_1_5 : decide (((73,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey73_1_5

theorem case3PortValue73_1_6 : case3RowOk ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).2).2).1))
#print axioms case3PortValue73_1_6

theorem case3PortKey73_1_6 : decide (((73,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey73_1_6

theorem case3PortValue73_1_7 : case3RowOk ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_1_0_batch).2).2).2))
#print axioms case3PortValue73_1_7

theorem case3PortKey73_1_7 : decide (((73,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey73_1_7

theorem case3PortValues73Part1 : case3R73Part1.all case3RowOk = true := by
  simp only [case3R73Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_1_0, case3PortValue73_1_1, case3PortValue73_1_2, case3PortValue73_1_3, case3PortValue73_1_4, case3PortValue73_1_5, case3PortValue73_1_6, case3PortValue73_1_7]
#print axioms case3PortValues73Part1

theorem case3PortKeys73Part1 : case3R73Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_1_0, case3PortKey73_1_1, case3PortKey73_1_2, case3PortKey73_1_3, case3PortKey73_1_4, case3PortKey73_1_5, case3PortKey73_1_6, case3PortKey73_1_7, True.intro⟩
#print axioms case3PortKeys73Part1

private theorem case3PortValue73_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry160.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry161.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry165.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry166.2))) && (((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry174.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry187.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry188.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry189.2)))) = true := by decide +kernel

theorem case3PortValue73_2_0 : case3RowOk ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry160 case3PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).1).1).1))
#print axioms case3PortValue73_2_0

theorem case3PortKey73_2_0 : decide (((73,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey73_2_0

theorem case3PortValue73_2_1 : case3RowOk ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry161 case3PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).1).1).2))
#print axioms case3PortValue73_2_1

theorem case3PortKey73_2_1 : decide (((73,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey73_2_1

theorem case3PortValue73_2_2 : case3RowOk ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry165 case3PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).1).2).1))
#print axioms case3PortValue73_2_2

theorem case3PortKey73_2_2 : decide (((73,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey73_2_2

theorem case3PortValue73_2_3 : case3RowOk ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry166 case3PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).1).2).2))
#print axioms case3PortValue73_2_3

theorem case3PortKey73_2_3 : decide (((73,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey73_2_3

theorem case3PortValue73_2_4 : case3RowOk ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry174 case3PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).2).1).1))
#print axioms case3PortValue73_2_4

theorem case3PortKey73_2_4 : decide (((73,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey73_2_4

theorem case3PortValue73_2_5 : case3RowOk ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry187 case3PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).2).1).2))
#print axioms case3PortValue73_2_5

theorem case3PortKey73_2_5 : decide (((73,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey73_2_5

theorem case3PortValue73_2_6 : case3RowOk ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry188 case3PortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).2).2).1))
#print axioms case3PortValue73_2_6

theorem case3PortKey73_2_6 : decide (((73,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem188)
#print axioms case3PortKey73_2_6

theorem case3PortValue73_2_7 : case3RowOk ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry189 case3PortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_2_0_batch).2).2).2))
#print axioms case3PortValue73_2_7

theorem case3PortKey73_2_7 : decide (((73,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem189)
#print axioms case3PortKey73_2_7

theorem case3PortValues73Part2 : case3R73Part2.all case3RowOk = true := by
  simp only [case3R73Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_2_0, case3PortValue73_2_1, case3PortValue73_2_2, case3PortValue73_2_3, case3PortValue73_2_4, case3PortValue73_2_5, case3PortValue73_2_6, case3PortValue73_2_7]
#print axioms case3PortValues73Part2

theorem case3PortKeys73Part2 : case3R73Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_2_0, case3PortKey73_2_1, case3PortKey73_2_2, case3PortKey73_2_3, case3PortKey73_2_4, case3PortKey73_2_5, case3PortKey73_2_6, case3PortKey73_2_7, True.intro⟩
#print axioms case3PortKeys73Part2

private theorem case3PortValue73_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry194.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry209.2))) && (((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry211.2)) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry212.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue73_3_0 : case3RowOk ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry194 case3PortBLookup194 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).1).1).1))
#print axioms case3PortValue73_3_0

theorem case3PortKey73_3_0 : decide (((73,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem194)
#print axioms case3PortKey73_3_0

theorem case3PortValue73_3_1 : case3RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).1).1).2))
#print axioms case3PortValue73_3_1

theorem case3PortKey73_3_1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey73_3_1

theorem case3PortValue73_3_2 : case3RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).1).2).1))
#print axioms case3PortValue73_3_2

theorem case3PortKey73_3_2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey73_3_2

theorem case3PortValue73_3_3 : case3RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).1).2).2))
#print axioms case3PortValue73_3_3

theorem case3PortKey73_3_3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey73_3_3

theorem case3PortValue73_3_4 : case3RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).2).1).1))
#print axioms case3PortValue73_3_4

theorem case3PortKey73_3_4 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey73_3_4

theorem case3PortValue73_3_5 : case3RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).2).1).2))
#print axioms case3PortValue73_3_5

theorem case3PortKey73_3_5 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey73_3_5

theorem case3PortValue73_3_6 : case3RowOk ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).2).2).1))
#print axioms case3PortValue73_3_6

theorem case3PortKey73_3_6 : decide (((73,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey73_3_6

theorem case3PortValue73_3_7 : case3RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_3_0_batch).2).2).2))
#print axioms case3PortValue73_3_7

theorem case3PortKey73_3_7 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey73_3_7

theorem case3PortValues73Part3 : case3R73Part3.all case3RowOk = true := by
  simp only [case3R73Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_3_0, case3PortValue73_3_1, case3PortValue73_3_2, case3PortValue73_3_3, case3PortValue73_3_4, case3PortValue73_3_5, case3PortValue73_3_6, case3PortValue73_3_7]
#print axioms case3PortValues73Part3

theorem case3PortKeys73Part3 : case3R73Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_3_0, case3PortKey73_3_1, case3PortKey73_3_2, case3PortKey73_3_3, case3PortKey73_3_4, case3PortKey73_3_5, case3PortKey73_3_6, case3PortKey73_3_7, True.intro⟩
#print axioms case3PortKeys73Part3

private theorem case3PortValue73_4_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry214.2) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry216.2))) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry217.2) && ((sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry218.2) && (sparseRow (case3LookupBlock case3BlockCache 73) case3BEntry219.2)))) = true := by decide +kernel

theorem case3PortValue73_4_0 : case3RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue73_4_0_batch).1).1))
#print axioms case3PortValue73_4_0

theorem case3PortKey73_4_0 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey73_4_0

theorem case3PortValue73_4_1 : case3RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_4_0_batch).1).2).1))
#print axioms case3PortValue73_4_1

theorem case3PortKey73_4_1 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey73_4_1

theorem case3PortValue73_4_2 : case3RowOk ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_4_0_batch).1).2).2))
#print axioms case3PortValue73_4_2

theorem case3PortKey73_4_2 : decide (((73,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey73_4_2

theorem case3PortValue73_4_3 : case3RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue73_4_0_batch).2).1))
#print axioms case3PortValue73_4_3

theorem case3PortKey73_4_3 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey73_4_3

theorem case3PortValue73_4_4 : case3RowOk ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_4_0_batch).2).2).1))
#print axioms case3PortValue73_4_4

theorem case3PortKey73_4_4 : decide (((73,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey73_4_4

theorem case3PortValue73_4_5 : case3RowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 73 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue73_4_0_batch).2).2).2))
#print axioms case3PortValue73_4_5

theorem case3PortKey73_4_5 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey73_4_5

theorem case3PortValues73Part4 : case3R73Part4.all case3RowOk = true := by
  simp only [case3R73Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_4_0, case3PortValue73_4_1, case3PortValue73_4_2, case3PortValue73_4_3, case3PortValue73_4_4, case3PortValue73_4_5]
#print axioms case3PortValues73Part4

theorem case3PortKeys73Part4 : case3R73Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_4_0, case3PortKey73_4_1, case3PortKey73_4_2, case3PortKey73_4_3, case3PortKey73_4_4, case3PortKey73_4_5, True.intro⟩
#print axioms case3PortKeys73Part4

theorem case3PortValues73 : case3R73.all case3RowOk = true := by
  simp only [case3R73, List.all_append, Bool.true_and, case3PortValues73Part0, case3PortValues73Part1, case3PortValues73Part2, case3PortValues73Part3, case3PortValues73Part4]
#print axioms case3PortValues73

theorem case3PortKeys73 : case3R73.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73, List.all_append, Bool.true_and, case3PortKeys73Part0, case3PortKeys73Part1, case3PortKeys73Part2, case3PortKeys73Part3, case3PortKeys73Part4]
#print axioms case3PortKeys73

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue74_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry150.2)))) = true := by decide +kernel

theorem case3PortValue74_0_0 : case3RowOk ((74,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).1).1).1))
#print axioms case3PortValue74_0_0

theorem case3PortKey74_0_0 : decide (((74,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey74_0_0

theorem case3PortValue74_0_1 : case3RowOk ((74,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).1).1).2))
#print axioms case3PortValue74_0_1

theorem case3PortKey74_0_1 : decide (((74,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey74_0_1

theorem case3PortValue74_0_2 : case3RowOk ((74,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).1).2).1))
#print axioms case3PortValue74_0_2

theorem case3PortKey74_0_2 : decide (((74,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey74_0_2

theorem case3PortValue74_0_3 : case3RowOk ((74,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).1).2).2))
#print axioms case3PortValue74_0_3

theorem case3PortKey74_0_3 : decide (((74,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey74_0_3

theorem case3PortValue74_0_4 : case3RowOk ((74,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).2).1).1))
#print axioms case3PortValue74_0_4

theorem case3PortKey74_0_4 : decide (((74,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey74_0_4

theorem case3PortValue74_0_5 : case3RowOk ((74,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).2).1).2))
#print axioms case3PortValue74_0_5

theorem case3PortKey74_0_5 : decide (((74,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey74_0_5

theorem case3PortValue74_0_6 : case3RowOk ((74,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).2).2).1))
#print axioms case3PortValue74_0_6

theorem case3PortKey74_0_6 : decide (((74,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey74_0_6

theorem case3PortValue74_0_7 : case3RowOk ((74,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_0_0_batch).2).2).2))
#print axioms case3PortValue74_0_7

theorem case3PortKey74_0_7 : decide (((74,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey74_0_7

theorem case3PortValues74Part0 : case3R74Part0.all case3RowOk = true := by
  simp only [case3R74Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue74_0_0, case3PortValue74_0_1, case3PortValue74_0_2, case3PortValue74_0_3, case3PortValue74_0_4, case3PortValue74_0_5, case3PortValue74_0_6, case3PortValue74_0_7]
#print axioms case3PortValues74Part0

theorem case3PortKeys74Part0 : case3R74Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R74Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey74_0_0, case3PortKey74_0_1, case3PortKey74_0_2, case3PortKey74_0_3, case3PortKey74_0_4, case3PortKey74_0_5, case3PortKey74_0_6, case3PortKey74_0_7, True.intro⟩
#print axioms case3PortKeys74Part0

private theorem case3PortValue74_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry151.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry152.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry159.2))) && (((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry187.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry209.2)))) = true := by decide +kernel

theorem case3PortValue74_1_0 : case3RowOk ((74,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).1).1).1))
#print axioms case3PortValue74_1_0

theorem case3PortKey74_1_0 : decide (((74,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey74_1_0

theorem case3PortValue74_1_1 : case3RowOk ((74,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).1).1).2))
#print axioms case3PortValue74_1_1

theorem case3PortKey74_1_1 : decide (((74,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey74_1_1

theorem case3PortValue74_1_2 : case3RowOk ((74,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).1).2).1))
#print axioms case3PortValue74_1_2

theorem case3PortKey74_1_2 : decide (((74,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey74_1_2

theorem case3PortValue74_1_3 : case3RowOk ((74,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).1).2).2))
#print axioms case3PortValue74_1_3

theorem case3PortKey74_1_3 : decide (((74,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey74_1_3

theorem case3PortValue74_1_4 : case3RowOk ((74,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry187 case3PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).2).1).1))
#print axioms case3PortValue74_1_4

theorem case3PortKey74_1_4 : decide (((74,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey74_1_4

theorem case3PortValue74_1_5 : case3RowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).2).1).2))
#print axioms case3PortValue74_1_5

theorem case3PortKey74_1_5 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey74_1_5

theorem case3PortValue74_1_6 : case3RowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).2).2).1))
#print axioms case3PortValue74_1_6

theorem case3PortKey74_1_6 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey74_1_6

theorem case3PortValue74_1_7 : case3RowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_1_0_batch).2).2).2))
#print axioms case3PortValue74_1_7

theorem case3PortKey74_1_7 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey74_1_7

theorem case3PortValues74Part1 : case3R74Part1.all case3RowOk = true := by
  simp only [case3R74Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue74_1_0, case3PortValue74_1_1, case3PortValue74_1_2, case3PortValue74_1_3, case3PortValue74_1_4, case3PortValue74_1_5, case3PortValue74_1_6, case3PortValue74_1_7]
#print axioms case3PortValues74Part1

theorem case3PortKeys74Part1 : case3R74Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R74Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey74_1_0, case3PortKey74_1_1, case3PortKey74_1_2, case3PortKey74_1_3, case3PortKey74_1_4, case3PortKey74_1_5, case3PortKey74_1_6, case3PortKey74_1_7, True.intro⟩
#print axioms case3PortKeys74Part1

private theorem case3PortValue74_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry211.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry212.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry221.2))) && (((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry214.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry216.2)))) = true := by decide +kernel

theorem case3PortValue74_2_0 : case3RowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).1).1).1))
#print axioms case3PortValue74_2_0

theorem case3PortKey74_2_0 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey74_2_0

theorem case3PortValue74_2_1 : case3RowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).1).1).2))
#print axioms case3PortValue74_2_1

theorem case3PortKey74_2_1 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey74_2_1

theorem case3PortValue74_2_2 : case3RowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).1).2).1))
#print axioms case3PortValue74_2_2

theorem case3PortKey74_2_2 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey74_2_2

theorem case3PortValue74_2_3 : case3RowOk ((74,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).1).2).2))
#print axioms case3PortValue74_2_3

theorem case3PortKey74_2_3 : decide (((74,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey74_2_3

theorem case3PortValue74_2_4 : case3RowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).2).1).1))
#print axioms case3PortValue74_2_4

theorem case3PortKey74_2_4 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey74_2_4

theorem case3PortValue74_2_5 : case3RowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).2).1).2))
#print axioms case3PortValue74_2_5

theorem case3PortKey74_2_5 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey74_2_5

theorem case3PortValue74_2_6 : case3RowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).2).2).1))
#print axioms case3PortValue74_2_6

theorem case3PortKey74_2_6 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey74_2_6

theorem case3PortValue74_2_7 : case3RowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_2_0_batch).2).2).2))
#print axioms case3PortValue74_2_7

theorem case3PortKey74_2_7 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey74_2_7

theorem case3PortValues74Part2 : case3R74Part2.all case3RowOk = true := by
  simp only [case3R74Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue74_2_0, case3PortValue74_2_1, case3PortValue74_2_2, case3PortValue74_2_3, case3PortValue74_2_4, case3PortValue74_2_5, case3PortValue74_2_6, case3PortValue74_2_7]
#print axioms case3PortValues74Part2

theorem case3PortKeys74Part2 : case3R74Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R74Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey74_2_0, case3PortKey74_2_1, case3PortKey74_2_2, case3PortKey74_2_3, case3PortKey74_2_4, case3PortKey74_2_5, case3PortKey74_2_6, case3PortKey74_2_7, True.intro⟩
#print axioms case3PortKeys74Part2

private theorem case3PortValue74_3_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry222.2) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry218.2))) && (((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry224.2)) && ((sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry219.2) && (sparseRow (case3LookupBlock case3BlockCache 74) case3BEntry220.2)))) = true := by decide +kernel

theorem case3PortValue74_3_0 : case3RowOk ((74,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).1).1))
#print axioms case3PortValue74_3_0

theorem case3PortKey74_3_0 : decide (((74,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey74_3_0

theorem case3PortValue74_3_1 : case3RowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).1).2).1))
#print axioms case3PortValue74_3_1

theorem case3PortKey74_3_1 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey74_3_1

theorem case3PortValue74_3_2 : case3RowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).1).2).2))
#print axioms case3PortValue74_3_2

theorem case3PortKey74_3_2 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey74_3_2

theorem case3PortValue74_3_3 : case3RowOk ((74,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).2).1).1))
#print axioms case3PortValue74_3_3

theorem case3PortKey74_3_3 : decide (((74,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey74_3_3

theorem case3PortValue74_3_4 : case3RowOk ((74,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).2).1).2))
#print axioms case3PortValue74_3_4

theorem case3PortKey74_3_4 : decide (((74,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey74_3_4

theorem case3PortValue74_3_5 : case3RowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).2).2).1))
#print axioms case3PortValue74_3_5

theorem case3PortKey74_3_5 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey74_3_5

theorem case3PortValue74_3_6 : case3RowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 74 case3BEntry220 case3PortBLookup220 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue74_3_0_batch).2).2).2))
#print axioms case3PortValue74_3_6

theorem case3PortKey74_3_6 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey74_3_6

theorem case3PortValues74Part3 : case3R74Part3.all case3RowOk = true := by
  simp only [case3R74Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue74_3_0, case3PortValue74_3_1, case3PortValue74_3_2, case3PortValue74_3_3, case3PortValue74_3_4, case3PortValue74_3_5, case3PortValue74_3_6]
#print axioms case3PortValues74Part3

theorem case3PortKeys74Part3 : case3R74Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R74Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey74_3_0, case3PortKey74_3_1, case3PortKey74_3_2, case3PortKey74_3_3, case3PortKey74_3_4, case3PortKey74_3_5, case3PortKey74_3_6, True.intro⟩
#print axioms case3PortKeys74Part3

theorem case3PortValues74 : case3R74.all case3RowOk = true := by
  simp only [case3R74, List.all_append, Bool.true_and, case3PortValues74Part0, case3PortValues74Part1, case3PortValues74Part2, case3PortValues74Part3]
#print axioms case3PortValues74

theorem case3PortKeys74 : case3R74.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R74, List.all_append, Bool.true_and, case3PortKeys74Part0, case3PortKeys74Part1, case3PortKeys74Part2, case3PortKeys74Part3]
#print axioms case3PortKeys74

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue75_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry150.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry208.2)))) = true := by decide +kernel

theorem case3PortValue75_0_0 : case3RowOk ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).1).1).1))
#print axioms case3PortValue75_0_0

theorem case3PortKey75_0_0 : decide (((75,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey75_0_0

theorem case3PortValue75_0_1 : case3RowOk ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).1).1).2))
#print axioms case3PortValue75_0_1

theorem case3PortKey75_0_1 : decide (((75,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey75_0_1

theorem case3PortValue75_0_2 : case3RowOk ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).1).2).1))
#print axioms case3PortValue75_0_2

theorem case3PortKey75_0_2 : decide (((75,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey75_0_2

theorem case3PortValue75_0_3 : case3RowOk ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).1).2).2))
#print axioms case3PortValue75_0_3

theorem case3PortKey75_0_3 : decide (((75,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey75_0_3

theorem case3PortValue75_0_4 : case3RowOk ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).2).1).1))
#print axioms case3PortValue75_0_4

theorem case3PortKey75_0_4 : decide (((75,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey75_0_4

theorem case3PortValue75_0_5 : case3RowOk ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).2).1).2))
#print axioms case3PortValue75_0_5

theorem case3PortKey75_0_5 : decide (((75,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey75_0_5

theorem case3PortValue75_0_6 : case3RowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).2).2).1))
#print axioms case3PortValue75_0_6

theorem case3PortKey75_0_6 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey75_0_6

theorem case3PortValue75_0_7 : case3RowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_0_0_batch).2).2).2))
#print axioms case3PortValue75_0_7

theorem case3PortKey75_0_7 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey75_0_7

theorem case3PortValues75Part0 : case3R75Part0.all case3RowOk = true := by
  simp only [case3R75Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_0_0, case3PortValue75_0_1, case3PortValue75_0_2, case3PortValue75_0_3, case3PortValue75_0_4, case3PortValue75_0_5, case3PortValue75_0_6, case3PortValue75_0_7]
#print axioms case3PortValues75Part0

theorem case3PortKeys75Part0 : case3R75Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_0_0, case3PortKey75_0_1, case3PortKey75_0_2, case3PortKey75_0_3, case3PortKey75_0_4, case3PortKey75_0_5, case3PortKey75_0_6, case3PortKey75_0_7, True.intro⟩
#print axioms case3PortKeys75Part0

private theorem case3PortValue75_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry210.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry212.2))) && (((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry227.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue75_1_0 : case3RowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).1).1).1))
#print axioms case3PortValue75_1_0

theorem case3PortKey75_1_0 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey75_1_0

theorem case3PortValue75_1_1 : case3RowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).1).1).2))
#print axioms case3PortValue75_1_1

theorem case3PortKey75_1_1 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey75_1_1

theorem case3PortValue75_1_2 : case3RowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).1).2).1))
#print axioms case3PortValue75_1_2

theorem case3PortKey75_1_2 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey75_1_2

theorem case3PortValue75_1_3 : case3RowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).1).2).2))
#print axioms case3PortValue75_1_3

theorem case3PortKey75_1_3 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey75_1_3

theorem case3PortValue75_1_4 : case3RowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).2).1).1))
#print axioms case3PortValue75_1_4

theorem case3PortKey75_1_4 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey75_1_4

theorem case3PortValue75_1_5 : case3RowOk ((75,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry227 case3PortBLookup227 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).2).1).2))
#print axioms case3PortValue75_1_5

theorem case3PortKey75_1_5 : decide (((75,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey75_1_5

theorem case3PortValue75_1_6 : case3RowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).2).2).1))
#print axioms case3PortValue75_1_6

theorem case3PortKey75_1_6 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey75_1_6

theorem case3PortValue75_1_7 : case3RowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_1_0_batch).2).2).2))
#print axioms case3PortValue75_1_7

theorem case3PortKey75_1_7 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey75_1_7

theorem case3PortValues75Part1 : case3R75Part1.all case3RowOk = true := by
  simp only [case3R75Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_1_0, case3PortValue75_1_1, case3PortValue75_1_2, case3PortValue75_1_3, case3PortValue75_1_4, case3PortValue75_1_5, case3PortValue75_1_6, case3PortValue75_1_7]
#print axioms case3PortValues75Part1

theorem case3PortKeys75Part1 : case3R75Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_1_0, case3PortKey75_1_1, case3PortKey75_1_2, case3PortKey75_1_3, case3PortKey75_1_4, case3PortKey75_1_5, case3PortKey75_1_6, case3PortKey75_1_7, True.intro⟩
#print axioms case3PortKeys75Part1

private theorem case3PortValue75_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry216.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry222.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry228.2))) && (((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry218.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry229.2)))) = true := by decide +kernel

theorem case3PortValue75_2_0 : case3RowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).1).1).1))
#print axioms case3PortValue75_2_0

theorem case3PortKey75_2_0 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey75_2_0

theorem case3PortValue75_2_1 : case3RowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).1).1).2))
#print axioms case3PortValue75_2_1

theorem case3PortKey75_2_1 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey75_2_1

theorem case3PortValue75_2_2 : case3RowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).1).2).1))
#print axioms case3PortValue75_2_2

theorem case3PortKey75_2_2 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey75_2_2

theorem case3PortValue75_2_3 : case3RowOk ((75,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry228 case3PortBLookup228 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).1).2).2))
#print axioms case3PortValue75_2_3

theorem case3PortKey75_2_3 : decide (((75,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey75_2_3

theorem case3PortValue75_2_4 : case3RowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).2).1).1))
#print axioms case3PortValue75_2_4

theorem case3PortKey75_2_4 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey75_2_4

theorem case3PortValue75_2_5 : case3RowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).2).1).2))
#print axioms case3PortValue75_2_5

theorem case3PortKey75_2_5 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey75_2_5

theorem case3PortValue75_2_6 : case3RowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).2).2).1))
#print axioms case3PortValue75_2_6

theorem case3PortKey75_2_6 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey75_2_6

theorem case3PortValue75_2_7 : case3RowOk ((75,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry229 case3PortBLookup229 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_2_0_batch).2).2).2))
#print axioms case3PortValue75_2_7

theorem case3PortKey75_2_7 : decide (((75,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey75_2_7

theorem case3PortValues75Part2 : case3R75Part2.all case3RowOk = true := by
  simp only [case3R75Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_2_0, case3PortValue75_2_1, case3PortValue75_2_2, case3PortValue75_2_3, case3PortValue75_2_4, case3PortValue75_2_5, case3PortValue75_2_6, case3PortValue75_2_7]
#print axioms case3PortValues75Part2

theorem case3PortKeys75Part2 : case3R75Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_2_0, case3PortKey75_2_1, case3PortKey75_2_2, case3PortKey75_2_3, case3PortKey75_2_4, case3PortKey75_2_5, case3PortKey75_2_6, case3PortKey75_2_7, True.intro⟩
#print axioms case3PortKeys75Part2

private theorem case3PortValue75_3_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry224.2) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry230.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry238.2))) && (((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry219.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry220.2)) && ((sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry225.2) && (sparseRow (case3LookupBlock case3BlockCache 75) case3BEntry226.2)))) = true := by decide +kernel

theorem case3PortValue75_3_0 : case3RowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).1).1))
#print axioms case3PortValue75_3_0

theorem case3PortKey75_3_0 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey75_3_0

theorem case3PortValue75_3_1 : case3RowOk ((75,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry230 case3PortBLookup230 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).1).2).1))
#print axioms case3PortValue75_3_1

theorem case3PortKey75_3_1 : decide (((75,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey75_3_1

theorem case3PortValue75_3_2 : case3RowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).1).2).2))
#print axioms case3PortValue75_3_2

theorem case3PortKey75_3_2 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey75_3_2

theorem case3PortValue75_3_3 : case3RowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).2).1).1))
#print axioms case3PortValue75_3_3

theorem case3PortKey75_3_3 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey75_3_3

theorem case3PortValue75_3_4 : case3RowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry220 case3PortBLookup220 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).2).1).2))
#print axioms case3PortValue75_3_4

theorem case3PortKey75_3_4 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey75_3_4

theorem case3PortValue75_3_5 : case3RowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry225 case3PortBLookup225 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).2).2).1))
#print axioms case3PortValue75_3_5

theorem case3PortKey75_3_5 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey75_3_5

theorem case3PortValue75_3_6 : case3RowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 75 case3BEntry226 case3PortBLookup226 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue75_3_0_batch).2).2).2))
#print axioms case3PortValue75_3_6

theorem case3PortKey75_3_6 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey75_3_6

theorem case3PortValues75Part3 : case3R75Part3.all case3RowOk = true := by
  simp only [case3R75Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_3_0, case3PortValue75_3_1, case3PortValue75_3_2, case3PortValue75_3_3, case3PortValue75_3_4, case3PortValue75_3_5, case3PortValue75_3_6]
#print axioms case3PortValues75Part3

theorem case3PortKeys75Part3 : case3R75Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_3_0, case3PortKey75_3_1, case3PortKey75_3_2, case3PortKey75_3_3, case3PortKey75_3_4, case3PortKey75_3_5, case3PortKey75_3_6, True.intro⟩
#print axioms case3PortKeys75Part3

theorem case3PortValues75 : case3R75.all case3RowOk = true := by
  simp only [case3R75, List.all_append, Bool.true_and, case3PortValues75Part0, case3PortValues75Part1, case3PortValues75Part2, case3PortValues75Part3]
#print axioms case3PortValues75

theorem case3PortKeys75 : case3R75.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75, List.all_append, Bool.true_and, case3PortKeys75Part0, case3PortKeys75Part1, case3PortKeys75Part2, case3PortKeys75Part3]
#print axioms case3PortKeys75

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue76_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry208.2))) && (((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry210.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry212.2)))) = true := by decide +kernel

theorem case3PortValue76_0_0 : case3RowOk ((76,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).1).1).1))
#print axioms case3PortValue76_0_0

theorem case3PortKey76_0_0 : decide (((76,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey76_0_0

theorem case3PortValue76_0_1 : case3RowOk ((76,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).1).1).2))
#print axioms case3PortValue76_0_1

theorem case3PortKey76_0_1 : decide (((76,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey76_0_1

theorem case3PortValue76_0_2 : case3RowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).1).2).1))
#print axioms case3PortValue76_0_2

theorem case3PortKey76_0_2 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey76_0_2

theorem case3PortValue76_0_3 : case3RowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).1).2).2))
#print axioms case3PortValue76_0_3

theorem case3PortKey76_0_3 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey76_0_3

theorem case3PortValue76_0_4 : case3RowOk ((76,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).2).1).1))
#print axioms case3PortValue76_0_4

theorem case3PortKey76_0_4 : decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey76_0_4

theorem case3PortValue76_0_5 : case3RowOk ((76,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).2).1).2))
#print axioms case3PortValue76_0_5

theorem case3PortKey76_0_5 : decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey76_0_5

theorem case3PortValue76_0_6 : case3RowOk ((76,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).2).2).1))
#print axioms case3PortValue76_0_6

theorem case3PortKey76_0_6 : decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey76_0_6

theorem case3PortValue76_0_7 : case3RowOk ((76,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_0_0_batch).2).2).2))
#print axioms case3PortValue76_0_7

theorem case3PortKey76_0_7 : decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey76_0_7

theorem case3PortValues76Part0 : case3R76Part0.all case3RowOk = true := by
  simp only [case3R76Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue76_0_0, case3PortValue76_0_1, case3PortValue76_0_2, case3PortValue76_0_3, case3PortValue76_0_4, case3PortValue76_0_5, case3PortValue76_0_6, case3PortValue76_0_7]
#print axioms case3PortValues76Part0

theorem case3PortKeys76Part0 : case3R76Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R76Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey76_0_0, case3PortKey76_0_1, case3PortKey76_0_2, case3PortKey76_0_3, case3PortKey76_0_4, case3PortKey76_0_5, case3PortKey76_0_6, case3PortKey76_0_7, True.intro⟩
#print axioms case3PortKeys76Part0

private theorem case3PortValue76_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry227.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry233.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry213.2))) && (((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry215.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry216.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry222.2)))) = true := by decide +kernel

theorem case3PortValue76_1_0 : case3RowOk ((76,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).1).1).1))
#print axioms case3PortValue76_1_0

theorem case3PortKey76_1_0 : decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey76_1_0

theorem case3PortValue76_1_1 : case3RowOk ((76,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry227 case3PortBLookup227 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).1).1).2))
#print axioms case3PortValue76_1_1

theorem case3PortKey76_1_1 : decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey76_1_1

theorem case3PortValue76_1_2 : case3RowOk ((76,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry233 case3PortBLookup233 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).1).2).1))
#print axioms case3PortValue76_1_2

theorem case3PortKey76_1_2 : decide (((76,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem233)
#print axioms case3PortKey76_1_2

theorem case3PortValue76_1_3 : case3RowOk ((76,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).1).2).2))
#print axioms case3PortValue76_1_3

theorem case3PortKey76_1_3 : decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey76_1_3

theorem case3PortValue76_1_4 : case3RowOk ((76,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).2).1).1))
#print axioms case3PortValue76_1_4

theorem case3PortKey76_1_4 : decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey76_1_4

theorem case3PortValue76_1_5 : case3RowOk ((76,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).2).1).2))
#print axioms case3PortValue76_1_5

theorem case3PortKey76_1_5 : decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey76_1_5

theorem case3PortValue76_1_6 : case3RowOk ((76,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).2).2).1))
#print axioms case3PortValue76_1_6

theorem case3PortKey76_1_6 : decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey76_1_6

theorem case3PortValue76_1_7 : case3RowOk ((76,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_1_0_batch).2).2).2))
#print axioms case3PortValue76_1_7

theorem case3PortKey76_1_7 : decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey76_1_7

theorem case3PortValues76Part1 : case3R76Part1.all case3RowOk = true := by
  simp only [case3R76Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue76_1_0, case3PortValue76_1_1, case3PortValue76_1_2, case3PortValue76_1_3, case3PortValue76_1_4, case3PortValue76_1_5, case3PortValue76_1_6, case3PortValue76_1_7]
#print axioms case3PortValues76Part1

theorem case3PortKeys76Part1 : case3R76Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R76Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey76_1_0, case3PortKey76_1_1, case3PortKey76_1_2, case3PortKey76_1_3, case3PortKey76_1_4, case3PortKey76_1_5, case3PortKey76_1_6, case3PortKey76_1_7, True.intro⟩
#print axioms case3PortKeys76Part1

private theorem case3PortValue76_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry228.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry234.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry218.2))) && (((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry229.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry235.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry224.2)))) = true := by decide +kernel

theorem case3PortValue76_2_0 : case3RowOk ((76,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry228 case3PortBLookup228 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).1).1).1))
#print axioms case3PortValue76_2_0

theorem case3PortKey76_2_0 : decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey76_2_0

theorem case3PortValue76_2_1 : case3RowOk ((76,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry234 case3PortBLookup234 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).1).1).2))
#print axioms case3PortValue76_2_1

theorem case3PortKey76_2_1 : decide (((76,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem234)
#print axioms case3PortKey76_2_1

theorem case3PortValue76_2_2 : case3RowOk ((76,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).1).2).1))
#print axioms case3PortValue76_2_2

theorem case3PortKey76_2_2 : decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey76_2_2

theorem case3PortValue76_2_3 : case3RowOk ((76,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).1).2).2))
#print axioms case3PortValue76_2_3

theorem case3PortKey76_2_3 : decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey76_2_3

theorem case3PortValue76_2_4 : case3RowOk ((76,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).2).1).1))
#print axioms case3PortValue76_2_4

theorem case3PortKey76_2_4 : decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey76_2_4

theorem case3PortValue76_2_5 : case3RowOk ((76,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry229 case3PortBLookup229 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).2).1).2))
#print axioms case3PortValue76_2_5

theorem case3PortKey76_2_5 : decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey76_2_5

theorem case3PortValue76_2_6 : case3RowOk ((76,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry235 case3PortBLookup235 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).2).2).1))
#print axioms case3PortValue76_2_6

theorem case3PortKey76_2_6 : decide (((76,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem235)
#print axioms case3PortKey76_2_6

theorem case3PortValue76_2_7 : case3RowOk ((76,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_2_0_batch).2).2).2))
#print axioms case3PortValue76_2_7

theorem case3PortKey76_2_7 : decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey76_2_7

theorem case3PortValues76Part2 : case3R76Part2.all case3RowOk = true := by
  simp only [case3R76Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue76_2_0, case3PortValue76_2_1, case3PortValue76_2_2, case3PortValue76_2_3, case3PortValue76_2_4, case3PortValue76_2_5, case3PortValue76_2_6, case3PortValue76_2_7]
#print axioms case3PortValues76Part2

theorem case3PortKeys76Part2 : case3R76Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R76Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey76_2_0, case3PortKey76_2_1, case3PortKey76_2_2, case3PortKey76_2_3, case3PortKey76_2_4, case3PortKey76_2_5, case3PortKey76_2_6, case3PortKey76_2_7, True.intro⟩
#print axioms case3PortKeys76Part2

private theorem case3PortValue76_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry230.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry236.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry237.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry238.2))) && (((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry239.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry249.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry251.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry219.2)))) = true := by decide +kernel

theorem case3PortValue76_3_0 : case3RowOk ((76,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry230 case3PortBLookup230 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).1).1).1))
#print axioms case3PortValue76_3_0

theorem case3PortKey76_3_0 : decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey76_3_0

theorem case3PortValue76_3_1 : case3RowOk ((76,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry236 case3PortBLookup236 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).1).1).2))
#print axioms case3PortValue76_3_1

theorem case3PortKey76_3_1 : decide (((76,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem236)
#print axioms case3PortKey76_3_1

theorem case3PortValue76_3_2 : case3RowOk ((76,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry237 case3PortBLookup237 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).1).2).1))
#print axioms case3PortValue76_3_2

theorem case3PortKey76_3_2 : decide (((76,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem237)
#print axioms case3PortKey76_3_2

theorem case3PortValue76_3_3 : case3RowOk ((76,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).1).2).2))
#print axioms case3PortValue76_3_3

theorem case3PortKey76_3_3 : decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey76_3_3

theorem case3PortValue76_3_4 : case3RowOk ((76,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry239 case3PortBLookup239 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).2).1).1))
#print axioms case3PortValue76_3_4

theorem case3PortKey76_3_4 : decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey76_3_4

theorem case3PortValue76_3_5 : case3RowOk ((76,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry249 case3PortBLookup249 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).2).1).2))
#print axioms case3PortValue76_3_5

theorem case3PortKey76_3_5 : decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem249)
#print axioms case3PortKey76_3_5

theorem case3PortValue76_3_6 : case3RowOk ((76,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry251 case3PortBLookup251 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).2).2).1))
#print axioms case3PortValue76_3_6

theorem case3PortKey76_3_6 : decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem251)
#print axioms case3PortKey76_3_6

theorem case3PortValue76_3_7 : case3RowOk ((76,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_3_0_batch).2).2).2))
#print axioms case3PortValue76_3_7

theorem case3PortKey76_3_7 : decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey76_3_7

theorem case3PortValues76Part3 : case3R76Part3.all case3RowOk = true := by
  simp only [case3R76Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue76_3_0, case3PortValue76_3_1, case3PortValue76_3_2, case3PortValue76_3_3, case3PortValue76_3_4, case3PortValue76_3_5, case3PortValue76_3_6, case3PortValue76_3_7]
#print axioms case3PortValues76Part3

theorem case3PortKeys76Part3 : case3R76Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R76Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey76_3_0, case3PortKey76_3_1, case3PortKey76_3_2, case3PortKey76_3_3, case3PortKey76_3_4, case3PortKey76_3_5, case3PortKey76_3_6, case3PortKey76_3_7, True.intro⟩
#print axioms case3PortKeys76Part3

private theorem case3PortValue76_4_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry220.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry225.2)) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry231.2) && ((sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry226.2) && (sparseRow (case3LookupBlock case3BlockCache 76) case3BEntry232.2)))) = true := by decide +kernel

theorem case3PortValue76_4_0 : case3RowOk ((76,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry220 case3PortBLookup220 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue76_4_0_batch).1).1))
#print axioms case3PortValue76_4_0

theorem case3PortKey76_4_0 : decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey76_4_0

theorem case3PortValue76_4_1 : case3RowOk ((76,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry225 case3PortBLookup225 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue76_4_0_batch).1).2))
#print axioms case3PortValue76_4_1

theorem case3PortKey76_4_1 : decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey76_4_1

theorem case3PortValue76_4_2 : case3RowOk ((76,⟨3,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry231 case3PortBLookup231 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue76_4_0_batch).2).1))
#print axioms case3PortValue76_4_2

theorem case3PortKey76_4_2 : decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem231)
#print axioms case3PortKey76_4_2

theorem case3PortValue76_4_3 : case3RowOk ((76,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry226 case3PortBLookup226 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_4_0_batch).2).2).1))
#print axioms case3PortValue76_4_3

theorem case3PortKey76_4_3 : decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey76_4_3

theorem case3PortValue76_4_4 : case3RowOk ((76,⟨3,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 76 case3BEntry232 case3PortBLookup232 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue76_4_0_batch).2).2).2))
#print axioms case3PortValue76_4_4

theorem case3PortKey76_4_4 : decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem232)
#print axioms case3PortKey76_4_4

theorem case3PortValues76Part4 : case3R76Part4.all case3RowOk = true := by
  simp only [case3R76Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue76_4_0, case3PortValue76_4_1, case3PortValue76_4_2, case3PortValue76_4_3, case3PortValue76_4_4]
#print axioms case3PortValues76Part4

theorem case3PortKeys76Part4 : case3R76Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R76Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey76_4_0, case3PortKey76_4_1, case3PortKey76_4_2, case3PortKey76_4_3, case3PortKey76_4_4, True.intro⟩
#print axioms case3PortKeys76Part4

theorem case3PortValues76 : case3R76.all case3RowOk = true := by
  simp only [case3R76, List.all_append, Bool.true_and, case3PortValues76Part0, case3PortValues76Part1, case3PortValues76Part2, case3PortValues76Part3, case3PortValues76Part4]
#print axioms case3PortValues76

theorem case3PortKeys76 : case3R76.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R76, List.all_append, Bool.true_and, case3PortKeys76Part0, case3PortKeys76Part1, case3PortKeys76Part2, case3PortKeys76Part3, case3PortKeys76Part4]
#print axioms case3PortKeys76

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue77_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry227.2)))) = true := by decide +kernel

theorem case3PortValue77_0_0 : case3RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).1).1).1))
#print axioms case3PortValue77_0_0

theorem case3PortKey77_0_0 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey77_0_0

theorem case3PortValue77_0_1 : case3RowOk ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).1).1).2))
#print axioms case3PortValue77_0_1

theorem case3PortKey77_0_1 : decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey77_0_1

theorem case3PortValue77_0_2 : case3RowOk ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).1).2).1))
#print axioms case3PortValue77_0_2

theorem case3PortKey77_0_2 : decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey77_0_2

theorem case3PortValue77_0_3 : case3RowOk ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).1).2).2))
#print axioms case3PortValue77_0_3

theorem case3PortKey77_0_3 : decide (((77,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey77_0_3

theorem case3PortValue77_0_4 : case3RowOk ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).2).1).1))
#print axioms case3PortValue77_0_4

theorem case3PortKey77_0_4 : decide (((77,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey77_0_4

theorem case3PortValue77_0_5 : case3RowOk ((77,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).2).1).2))
#print axioms case3PortValue77_0_5

theorem case3PortKey77_0_5 : decide (((77,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey77_0_5

theorem case3PortValue77_0_6 : case3RowOk ((77,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).2).2).1))
#print axioms case3PortValue77_0_6

theorem case3PortKey77_0_6 : decide (((77,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey77_0_6

theorem case3PortValue77_0_7 : case3RowOk ((77,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry227 case3PortBLookup227 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_0_0_batch).2).2).2))
#print axioms case3PortValue77_0_7

theorem case3PortKey77_0_7 : decide (((77,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey77_0_7

theorem case3PortValues77Part0 : case3R77Part0.all case3RowOk = true := by
  simp only [case3R77Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue77_0_0, case3PortValue77_0_1, case3PortValue77_0_2, case3PortValue77_0_3, case3PortValue77_0_4, case3PortValue77_0_5, case3PortValue77_0_6, case3PortValue77_0_7]
#print axioms case3PortValues77Part0

theorem case3PortKeys77Part0 : case3R77Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey77_0_0, case3PortKey77_0_1, case3PortKey77_0_2, case3PortKey77_0_3, case3PortKey77_0_4, case3PortKey77_0_5, case3PortKey77_0_6, case3PortKey77_0_7, True.intro⟩
#print axioms case3PortKeys77Part0

private theorem case3PortValue77_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry233.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry244.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry214.2))) && (((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry216.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry222.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry228.2)))) = true := by decide +kernel

theorem case3PortValue77_1_0 : case3RowOk ((77,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry233 case3PortBLookup233 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).1).1).1))
#print axioms case3PortValue77_1_0

theorem case3PortKey77_1_0 : decide (((77,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem233)
#print axioms case3PortKey77_1_0

theorem case3PortValue77_1_1 : case3RowOk ((77,⟨3,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry244 case3PortBLookup244 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).1).1).2))
#print axioms case3PortValue77_1_1

theorem case3PortKey77_1_1 : decide (((77,⟨3,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem244)
#print axioms case3PortKey77_1_1

theorem case3PortValue77_1_2 : case3RowOk ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).1).2).1))
#print axioms case3PortValue77_1_2

theorem case3PortKey77_1_2 : decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey77_1_2

theorem case3PortValue77_1_3 : case3RowOk ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).1).2).2))
#print axioms case3PortValue77_1_3

theorem case3PortKey77_1_3 : decide (((77,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey77_1_3

theorem case3PortValue77_1_4 : case3RowOk ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).2).1).1))
#print axioms case3PortValue77_1_4

theorem case3PortKey77_1_4 : decide (((77,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey77_1_4

theorem case3PortValue77_1_5 : case3RowOk ((77,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).2).1).2))
#print axioms case3PortValue77_1_5

theorem case3PortKey77_1_5 : decide (((77,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey77_1_5

theorem case3PortValue77_1_6 : case3RowOk ((77,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).2).2).1))
#print axioms case3PortValue77_1_6

theorem case3PortKey77_1_6 : decide (((77,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey77_1_6

theorem case3PortValue77_1_7 : case3RowOk ((77,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry228 case3PortBLookup228 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_1_0_batch).2).2).2))
#print axioms case3PortValue77_1_7

theorem case3PortKey77_1_7 : decide (((77,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey77_1_7

theorem case3PortValues77Part1 : case3R77Part1.all case3RowOk = true := by
  simp only [case3R77Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue77_1_0, case3PortValue77_1_1, case3PortValue77_1_2, case3PortValue77_1_3, case3PortValue77_1_4, case3PortValue77_1_5, case3PortValue77_1_6, case3PortValue77_1_7]
#print axioms case3PortValues77Part1

theorem case3PortKeys77Part1 : case3R77Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey77_1_0, case3PortKey77_1_1, case3PortKey77_1_2, case3PortKey77_1_3, case3PortKey77_1_4, case3PortKey77_1_5, case3PortKey77_1_6, case3PortKey77_1_7, True.intro⟩
#print axioms case3PortKeys77Part1

private theorem case3PortValue77_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry234.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry245.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry218.2))) && (((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry229.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry235.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry246.2)))) = true := by decide +kernel

theorem case3PortValue77_2_0 : case3RowOk ((77,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry234 case3PortBLookup234 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).1).1).1))
#print axioms case3PortValue77_2_0

theorem case3PortKey77_2_0 : decide (((77,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem234)
#print axioms case3PortKey77_2_0

theorem case3PortValue77_2_1 : case3RowOk ((77,⟨3,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry245 case3PortBLookup245 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).1).1).2))
#print axioms case3PortValue77_2_1

theorem case3PortKey77_2_1 : decide (((77,⟨3,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem245)
#print axioms case3PortKey77_2_1

theorem case3PortValue77_2_2 : case3RowOk ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).1).2).1))
#print axioms case3PortValue77_2_2

theorem case3PortKey77_2_2 : decide (((77,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey77_2_2

theorem case3PortValue77_2_3 : case3RowOk ((77,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).1).2).2))
#print axioms case3PortValue77_2_3

theorem case3PortKey77_2_3 : decide (((77,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey77_2_3

theorem case3PortValue77_2_4 : case3RowOk ((77,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).2).1).1))
#print axioms case3PortValue77_2_4

theorem case3PortKey77_2_4 : decide (((77,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey77_2_4

theorem case3PortValue77_2_5 : case3RowOk ((77,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry229 case3PortBLookup229 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).2).1).2))
#print axioms case3PortValue77_2_5

theorem case3PortKey77_2_5 : decide (((77,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey77_2_5

theorem case3PortValue77_2_6 : case3RowOk ((77,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry235 case3PortBLookup235 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).2).2).1))
#print axioms case3PortValue77_2_6

theorem case3PortKey77_2_6 : decide (((77,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem235)
#print axioms case3PortKey77_2_6

theorem case3PortValue77_2_7 : case3RowOk ((77,⟨3,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry246 case3PortBLookup246 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_2_0_batch).2).2).2))
#print axioms case3PortValue77_2_7

theorem case3PortKey77_2_7 : decide (((77,⟨3,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem246)
#print axioms case3PortKey77_2_7

theorem case3PortValues77Part2 : case3R77Part2.all case3RowOk = true := by
  simp only [case3R77Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue77_2_0, case3PortValue77_2_1, case3PortValue77_2_2, case3PortValue77_2_3, case3PortValue77_2_4, case3PortValue77_2_5, case3PortValue77_2_6, case3PortValue77_2_7]
#print axioms case3PortValues77Part2

theorem case3PortKeys77Part2 : case3R77Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey77_2_0, case3PortKey77_2_1, case3PortKey77_2_2, case3PortKey77_2_3, case3PortKey77_2_4, case3PortKey77_2_5, case3PortKey77_2_6, case3PortKey77_2_7, True.intro⟩
#print axioms case3PortKeys77Part2

private theorem case3PortValue77_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry224.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry230.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry236.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry247.2))) && (((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry237.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry248.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry238.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry239.2)))) = true := by decide +kernel

theorem case3PortValue77_3_0 : case3RowOk ((77,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).1).1).1))
#print axioms case3PortValue77_3_0

theorem case3PortKey77_3_0 : decide (((77,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey77_3_0

theorem case3PortValue77_3_1 : case3RowOk ((77,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry230 case3PortBLookup230 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).1).1).2))
#print axioms case3PortValue77_3_1

theorem case3PortKey77_3_1 : decide (((77,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey77_3_1

theorem case3PortValue77_3_2 : case3RowOk ((77,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry236 case3PortBLookup236 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).1).2).1))
#print axioms case3PortValue77_3_2

theorem case3PortKey77_3_2 : decide (((77,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem236)
#print axioms case3PortKey77_3_2

theorem case3PortValue77_3_3 : case3RowOk ((77,⟨3,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry247 case3PortBLookup247 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).1).2).2))
#print axioms case3PortValue77_3_3

theorem case3PortKey77_3_3 : decide (((77,⟨3,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem247)
#print axioms case3PortKey77_3_3

theorem case3PortValue77_3_4 : case3RowOk ((77,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry237 case3PortBLookup237 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).2).1).1))
#print axioms case3PortValue77_3_4

theorem case3PortKey77_3_4 : decide (((77,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem237)
#print axioms case3PortKey77_3_4

theorem case3PortValue77_3_5 : case3RowOk ((77,⟨3,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry248 case3PortBLookup248 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).2).1).2))
#print axioms case3PortValue77_3_5

theorem case3PortKey77_3_5 : decide (((77,⟨3,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem248)
#print axioms case3PortKey77_3_5

theorem case3PortValue77_3_6 : case3RowOk ((77,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).2).2).1))
#print axioms case3PortValue77_3_6

theorem case3PortKey77_3_6 : decide (((77,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey77_3_6

theorem case3PortValue77_3_7 : case3RowOk ((77,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry239 case3PortBLookup239 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_3_0_batch).2).2).2))
#print axioms case3PortValue77_3_7

theorem case3PortKey77_3_7 : decide (((77,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey77_3_7

theorem case3PortValues77Part3 : case3R77Part3.all case3RowOk = true := by
  simp only [case3R77Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue77_3_0, case3PortValue77_3_1, case3PortValue77_3_2, case3PortValue77_3_3, case3PortValue77_3_4, case3PortValue77_3_5, case3PortValue77_3_6, case3PortValue77_3_7]
#print axioms case3PortValues77Part3

theorem case3PortKeys77Part3 : case3R77Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey77_3_0, case3PortKey77_3_1, case3PortKey77_3_2, case3PortKey77_3_3, case3PortKey77_3_4, case3PortKey77_3_5, case3PortKey77_3_6, case3PortKey77_3_7, True.intro⟩
#print axioms case3PortKeys77Part3

private theorem case3PortValue77_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry249.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry250.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry263.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry251.2))) && (((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry252.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry265.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry267.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry219.2)))) = true := by decide +kernel

theorem case3PortValue77_4_0 : case3RowOk ((77,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry249 case3PortBLookup249 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).1).1).1))
#print axioms case3PortValue77_4_0

theorem case3PortKey77_4_0 : decide (((77,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem249)
#print axioms case3PortKey77_4_0

theorem case3PortValue77_4_1 : case3RowOk ((77,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry250 case3PortBLookup250 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).1).1).2))
#print axioms case3PortValue77_4_1

theorem case3PortKey77_4_1 : decide (((77,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem250)
#print axioms case3PortKey77_4_1

theorem case3PortValue77_4_2 : case3RowOk ((77,⟨3,1,1,2,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry263 case3PortBLookup263 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).1).2).1))
#print axioms case3PortValue77_4_2

theorem case3PortKey77_4_2 : decide (((77,⟨3,1,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem263)
#print axioms case3PortKey77_4_2

theorem case3PortValue77_4_3 : case3RowOk ((77,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry251 case3PortBLookup251 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).1).2).2))
#print axioms case3PortValue77_4_3

theorem case3PortKey77_4_3 : decide (((77,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem251)
#print axioms case3PortKey77_4_3

theorem case3PortValue77_4_4 : case3RowOk ((77,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry252 case3PortBLookup252 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).2).1).1))
#print axioms case3PortValue77_4_4

theorem case3PortKey77_4_4 : decide (((77,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem252)
#print axioms case3PortKey77_4_4

theorem case3PortValue77_4_5 : case3RowOk ((77,⟨3,1,1,2,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry265 case3PortBLookup265 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).2).1).2))
#print axioms case3PortValue77_4_5

theorem case3PortKey77_4_5 : decide (((77,⟨3,1,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem265)
#print axioms case3PortKey77_4_5

theorem case3PortValue77_4_6 : case3RowOk ((77,⟨3,1,1,2,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry267 case3PortBLookup267 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).2).2).1))
#print axioms case3PortValue77_4_6

theorem case3PortKey77_4_6 : decide (((77,⟨3,1,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem267)
#print axioms case3PortKey77_4_6

theorem case3PortValue77_4_7 : case3RowOk ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_4_0_batch).2).2).2))
#print axioms case3PortValue77_4_7

theorem case3PortKey77_4_7 : decide (((77,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey77_4_7

theorem case3PortValues77Part4 : case3R77Part4.all case3RowOk = true := by
  simp only [case3R77Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue77_4_0, case3PortValue77_4_1, case3PortValue77_4_2, case3PortValue77_4_3, case3PortValue77_4_4, case3PortValue77_4_5, case3PortValue77_4_6, case3PortValue77_4_7]
#print axioms case3PortValues77Part4

theorem case3PortKeys77Part4 : case3R77Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey77_4_0, case3PortKey77_4_1, case3PortKey77_4_2, case3PortKey77_4_3, case3PortKey77_4_4, case3PortKey77_4_5, case3PortKey77_4_6, case3PortKey77_4_7, True.intro⟩
#print axioms case3PortKeys77Part4

private theorem case3PortValue77_5_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry220.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry225.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry231.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry240.2))) && (((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry226.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry232.2)) && ((sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry241.2) && (sparseRow (case3LookupBlock case3BlockCache 77) case3BEntry242.2)))) = true := by decide +kernel

theorem case3PortValue77_5_0 : case3RowOk ((77,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry220 case3PortBLookup220 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).1).1).1))
#print axioms case3PortValue77_5_0

theorem case3PortKey77_5_0 : decide (((77,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey77_5_0

theorem case3PortValue77_5_1 : case3RowOk ((77,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry225 case3PortBLookup225 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).1).1).2))
#print axioms case3PortValue77_5_1

theorem case3PortKey77_5_1 : decide (((77,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey77_5_1

theorem case3PortValue77_5_2 : case3RowOk ((77,⟨3,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry231 case3PortBLookup231 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).1).2).1))
#print axioms case3PortValue77_5_2

theorem case3PortKey77_5_2 : decide (((77,⟨3,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem231)
#print axioms case3PortKey77_5_2

theorem case3PortValue77_5_3 : case3RowOk ((77,⟨3,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry240 case3PortBLookup240 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).1).2).2))
#print axioms case3PortValue77_5_3

theorem case3PortKey77_5_3 : decide (((77,⟨3,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem240)
#print axioms case3PortKey77_5_3

theorem case3PortValue77_5_4 : case3RowOk ((77,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry226 case3PortBLookup226 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).2).1).1))
#print axioms case3PortValue77_5_4

theorem case3PortKey77_5_4 : decide (((77,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey77_5_4

theorem case3PortValue77_5_5 : case3RowOk ((77,⟨3,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry232 case3PortBLookup232 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).2).1).2))
#print axioms case3PortValue77_5_5

theorem case3PortKey77_5_5 : decide (((77,⟨3,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem232)
#print axioms case3PortKey77_5_5

theorem case3PortValue77_5_6 : case3RowOk ((77,⟨3,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry241 case3PortBLookup241 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).2).2).1))
#print axioms case3PortValue77_5_6

theorem case3PortKey77_5_6 : decide (((77,⟨3,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem241)
#print axioms case3PortKey77_5_6

theorem case3PortValue77_5_7 : case3RowOk ((77,⟨3,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 77 case3BEntry242 case3PortBLookup242 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue77_5_0_batch).2).2).2))
#print axioms case3PortValue77_5_7

theorem case3PortKey77_5_7 : decide (((77,⟨3,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem242)
#print axioms case3PortKey77_5_7

theorem case3PortValues77Part5 : case3R77Part5.all case3RowOk = true := by
  simp only [case3R77Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue77_5_0, case3PortValue77_5_1, case3PortValue77_5_2, case3PortValue77_5_3, case3PortValue77_5_4, case3PortValue77_5_5, case3PortValue77_5_6, case3PortValue77_5_7]
#print axioms case3PortValues77Part5

theorem case3PortKeys77Part5 : case3R77Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey77_5_0, case3PortKey77_5_1, case3PortKey77_5_2, case3PortKey77_5_3, case3PortKey77_5_4, case3PortKey77_5_5, case3PortKey77_5_6, case3PortKey77_5_7, True.intro⟩
#print axioms case3PortKeys77Part5

theorem case3PortValues77 : case3R77.all case3RowOk = true := by
  simp only [case3R77, List.all_append, Bool.true_and, case3PortValues77Part0, case3PortValues77Part1, case3PortValues77Part2, case3PortValues77Part3, case3PortValues77Part4, case3PortValues77Part5]
#print axioms case3PortValues77

theorem case3PortKeys77 : case3R77.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R77, List.all_append, Bool.true_and, case3PortKeys77Part0, case3PortKeys77Part1, case3PortKeys77Part2, case3PortKeys77Part3, case3PortKeys77Part4, case3PortKeys77Part5]
#print axioms case3PortKeys77

end Conjectures.Erdos.P931.FourThree
