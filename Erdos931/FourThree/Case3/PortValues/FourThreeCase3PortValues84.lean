module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue84_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry144.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry145.2)))) = true := by decide +kernel

theorem case3PortValue84_0_0 : case3RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).1).1).1))
#print axioms case3PortValue84_0_0

theorem case3PortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey84_0_0

theorem case3PortValue84_0_1 : case3RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).1).1).2))
#print axioms case3PortValue84_0_1

theorem case3PortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey84_0_1

theorem case3PortValue84_0_2 : case3RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).1).2).1))
#print axioms case3PortValue84_0_2

theorem case3PortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey84_0_2

theorem case3PortValue84_0_3 : case3RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).1).2).2))
#print axioms case3PortValue84_0_3

theorem case3PortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey84_0_3

theorem case3PortValue84_0_4 : case3RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).2).1).1))
#print axioms case3PortValue84_0_4

theorem case3PortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey84_0_4

theorem case3PortValue84_0_5 : case3RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).2).1).2))
#print axioms case3PortValue84_0_5

theorem case3PortKey84_0_5 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey84_0_5

theorem case3PortValue84_0_6 : case3RowOk ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry144 case3PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).2).2).1))
#print axioms case3PortValue84_0_6

theorem case3PortKey84_0_6 : decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey84_0_6

theorem case3PortValue84_0_7 : case3RowOk ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry145 case3PortBLookup145 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_0_0_batch).2).2).2))
#print axioms case3PortValue84_0_7

theorem case3PortKey84_0_7 : decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey84_0_7

theorem case3PortValues84Part0 : case3R84Part0.all case3RowOk = true := by
  simp only [case3R84Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_0_0, case3PortValue84_0_1, case3PortValue84_0_2, case3PortValue84_0_3, case3PortValue84_0_4, case3PortValue84_0_5, case3PortValue84_0_6, case3PortValue84_0_7]
#print axioms case3PortValues84Part0

theorem case3PortKeys84Part0 : case3R84Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_0_0, case3PortKey84_0_1, case3PortKey84_0_2, case3PortKey84_0_3, case3PortKey84_0_4, case3PortKey84_0_5, case3PortKey84_0_6, case3PortKey84_0_7, True.intro⟩
#print axioms case3PortKeys84Part0

private theorem case3PortValue84_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry150.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry151.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry152.2))) && (((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry153.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry154.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry159.2)))) = true := by decide +kernel

theorem case3PortValue84_1_0 : case3RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).1).1).1))
#print axioms case3PortValue84_1_0

theorem case3PortKey84_1_0 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey84_1_0

theorem case3PortValue84_1_1 : case3RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).1).1).2))
#print axioms case3PortValue84_1_1

theorem case3PortKey84_1_1 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey84_1_1

theorem case3PortValue84_1_2 : case3RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).1).2).1))
#print axioms case3PortValue84_1_2

theorem case3PortKey84_1_2 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey84_1_2

theorem case3PortValue84_1_3 : case3RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).1).2).2))
#print axioms case3PortValue84_1_3

theorem case3PortKey84_1_3 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey84_1_3

theorem case3PortValue84_1_4 : case3RowOk ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry153 case3PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).2).1).1))
#print axioms case3PortValue84_1_4

theorem case3PortKey84_1_4 : decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey84_1_4

theorem case3PortValue84_1_5 : case3RowOk ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry154 case3PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).2).1).2))
#print axioms case3PortValue84_1_5

theorem case3PortKey84_1_5 : decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey84_1_5

theorem case3PortValue84_1_6 : case3RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).2).2).1))
#print axioms case3PortValue84_1_6

theorem case3PortKey84_1_6 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey84_1_6

theorem case3PortValue84_1_7 : case3RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_1_0_batch).2).2).2))
#print axioms case3PortValue84_1_7

theorem case3PortKey84_1_7 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey84_1_7

theorem case3PortValues84Part1 : case3R84Part1.all case3RowOk = true := by
  simp only [case3R84Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_1_0, case3PortValue84_1_1, case3PortValue84_1_2, case3PortValue84_1_3, case3PortValue84_1_4, case3PortValue84_1_5, case3PortValue84_1_6, case3PortValue84_1_7]
#print axioms case3PortValues84Part1

theorem case3PortKeys84Part1 : case3R84Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_1_0, case3PortKey84_1_1, case3PortKey84_1_2, case3PortKey84_1_3, case3PortKey84_1_4, case3PortKey84_1_5, case3PortKey84_1_6, case3PortKey84_1_7, True.intro⟩
#print axioms case3PortKeys84Part1

private theorem case3PortValue84_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry160.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry161.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry165.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry166.2))) && (((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry174.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry175.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry176.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry180.2)))) = true := by decide +kernel

theorem case3PortValue84_2_0 : case3RowOk ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry160 case3PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).1).1).1))
#print axioms case3PortValue84_2_0

theorem case3PortKey84_2_0 : decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey84_2_0

theorem case3PortValue84_2_1 : case3RowOk ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry161 case3PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).1).1).2))
#print axioms case3PortValue84_2_1

theorem case3PortKey84_2_1 : decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey84_2_1

theorem case3PortValue84_2_2 : case3RowOk ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry165 case3PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).1).2).1))
#print axioms case3PortValue84_2_2

theorem case3PortKey84_2_2 : decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey84_2_2

theorem case3PortValue84_2_3 : case3RowOk ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry166 case3PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).1).2).2))
#print axioms case3PortValue84_2_3

theorem case3PortKey84_2_3 : decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey84_2_3

theorem case3PortValue84_2_4 : case3RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry174 case3PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).2).1).1))
#print axioms case3PortValue84_2_4

theorem case3PortKey84_2_4 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey84_2_4

theorem case3PortValue84_2_5 : case3RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry175 case3PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).2).1).2))
#print axioms case3PortValue84_2_5

theorem case3PortKey84_2_5 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey84_2_5

theorem case3PortValue84_2_6 : case3RowOk ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry176 case3PortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).2).2).1))
#print axioms case3PortValue84_2_6

theorem case3PortKey84_2_6 : decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem176)
#print axioms case3PortKey84_2_6

theorem case3PortValue84_2_7 : case3RowOk ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry180 case3PortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_2_0_batch).2).2).2))
#print axioms case3PortValue84_2_7

theorem case3PortKey84_2_7 : decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem180)
#print axioms case3PortKey84_2_7

theorem case3PortValues84Part2 : case3R84Part2.all case3RowOk = true := by
  simp only [case3R84Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_2_0, case3PortValue84_2_1, case3PortValue84_2_2, case3PortValue84_2_3, case3PortValue84_2_4, case3PortValue84_2_5, case3PortValue84_2_6, case3PortValue84_2_7]
#print axioms case3PortValues84Part2

theorem case3PortKeys84Part2 : case3R84Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_2_0, case3PortKey84_2_1, case3PortKey84_2_2, case3PortKey84_2_3, case3PortKey84_2_4, case3PortKey84_2_5, case3PortKey84_2_6, case3PortKey84_2_7, True.intro⟩
#print axioms case3PortKeys84Part2

private theorem case3PortValue84_3_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry187.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry208.2) && ((sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 84) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue84_3_0 : case3RowOk ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry187 case3PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue84_3_0_batch).1).1))
#print axioms case3PortValue84_3_0

theorem case3PortKey84_3_0 : decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey84_3_0

theorem case3PortValue84_3_1 : case3RowOk ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue84_3_0_batch).1).2))
#print axioms case3PortValue84_3_1

theorem case3PortKey84_3_1 : decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey84_3_1

theorem case3PortValue84_3_2 : case3RowOk ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue84_3_0_batch).2).1))
#print axioms case3PortValue84_3_2

theorem case3PortKey84_3_2 : decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey84_3_2

theorem case3PortValue84_3_3 : case3RowOk ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_3_0_batch).2).2).1))
#print axioms case3PortValue84_3_3

theorem case3PortKey84_3_3 : decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey84_3_3

theorem case3PortValue84_3_4 : case3RowOk ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 84 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue84_3_0_batch).2).2).2))
#print axioms case3PortValue84_3_4

theorem case3PortKey84_3_4 : decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey84_3_4

theorem case3PortValues84Part3 : case3R84Part3.all case3RowOk = true := by
  simp only [case3R84Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_3_0, case3PortValue84_3_1, case3PortValue84_3_2, case3PortValue84_3_3, case3PortValue84_3_4]
#print axioms case3PortValues84Part3

theorem case3PortKeys84Part3 : case3R84Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_3_0, case3PortKey84_3_1, case3PortKey84_3_2, case3PortKey84_3_3, case3PortKey84_3_4, True.intro⟩
#print axioms case3PortKeys84Part3

theorem case3PortValues84 : case3R84.all case3RowOk = true := by
  simp only [case3R84, List.all_append, Bool.true_and, case3PortValues84Part0, case3PortValues84Part1, case3PortValues84Part2, case3PortValues84Part3]
#print axioms case3PortValues84

theorem case3PortKeys84 : case3R84.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84, List.all_append, Bool.true_and, case3PortKeys84Part0, case3PortKeys84Part1, case3PortKeys84Part2, case3PortKeys84Part3]
#print axioms case3PortKeys84

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue85_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry150.2)))) = true := by decide +kernel

theorem case3PortValue85_0_0 : case3RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).1).1).1))
#print axioms case3PortValue85_0_0

theorem case3PortKey85_0_0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey85_0_0

theorem case3PortValue85_0_1 : case3RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).1).1).2))
#print axioms case3PortValue85_0_1

theorem case3PortKey85_0_1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey85_0_1

theorem case3PortValue85_0_2 : case3RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).1).2).1))
#print axioms case3PortValue85_0_2

theorem case3PortKey85_0_2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey85_0_2

theorem case3PortValue85_0_3 : case3RowOk ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).1).2).2))
#print axioms case3PortValue85_0_3

theorem case3PortKey85_0_3 : decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey85_0_3

theorem case3PortValue85_0_4 : case3RowOk ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).2).1).1))
#print axioms case3PortValue85_0_4

theorem case3PortKey85_0_4 : decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey85_0_4

theorem case3PortValue85_0_5 : case3RowOk ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).2).1).2))
#print axioms case3PortValue85_0_5

theorem case3PortKey85_0_5 : decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey85_0_5

theorem case3PortValue85_0_6 : case3RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).2).2).1))
#print axioms case3PortValue85_0_6

theorem case3PortKey85_0_6 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey85_0_6

theorem case3PortValue85_0_7 : case3RowOk ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_0_0_batch).2).2).2))
#print axioms case3PortValue85_0_7

theorem case3PortKey85_0_7 : decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey85_0_7

theorem case3PortValues85Part0 : case3R85Part0.all case3RowOk = true := by
  simp only [case3R85Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue85_0_0, case3PortValue85_0_1, case3PortValue85_0_2, case3PortValue85_0_3, case3PortValue85_0_4, case3PortValue85_0_5, case3PortValue85_0_6, case3PortValue85_0_7]
#print axioms case3PortValues85Part0

theorem case3PortKeys85Part0 : case3R85Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R85Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey85_0_0, case3PortKey85_0_1, case3PortKey85_0_2, case3PortKey85_0_3, case3PortKey85_0_4, case3PortKey85_0_5, case3PortKey85_0_6, case3PortKey85_0_7, True.intro⟩
#print axioms case3PortKeys85Part0

private theorem case3PortValue85_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry151.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry152.2)) && ((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry159.2))) && (((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry210.2)))) = true := by decide +kernel

theorem case3PortValue85_1_0 : case3RowOk ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).1).1).1))
#print axioms case3PortValue85_1_0

theorem case3PortKey85_1_0 : decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey85_1_0

theorem case3PortValue85_1_1 : case3RowOk ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).1).1).2))
#print axioms case3PortValue85_1_1

theorem case3PortKey85_1_1 : decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey85_1_1

theorem case3PortValue85_1_2 : case3RowOk ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).1).2).1))
#print axioms case3PortValue85_1_2

theorem case3PortKey85_1_2 : decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey85_1_2

theorem case3PortValue85_1_3 : case3RowOk ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).1).2).2))
#print axioms case3PortValue85_1_3

theorem case3PortKey85_1_3 : decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey85_1_3

theorem case3PortValue85_1_4 : case3RowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).2).1).1))
#print axioms case3PortValue85_1_4

theorem case3PortKey85_1_4 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey85_1_4

theorem case3PortValue85_1_5 : case3RowOk ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).2).1).2))
#print axioms case3PortValue85_1_5

theorem case3PortKey85_1_5 : decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey85_1_5

theorem case3PortValue85_1_6 : case3RowOk ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).2).2).1))
#print axioms case3PortValue85_1_6

theorem case3PortKey85_1_6 : decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey85_1_6

theorem case3PortValue85_1_7 : case3RowOk ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue85_1_0_batch).2).2).2))
#print axioms case3PortValue85_1_7

theorem case3PortKey85_1_7 : decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey85_1_7

theorem case3PortValues85Part1 : case3R85Part1.all case3RowOk = true := by
  simp only [case3R85Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue85_1_0, case3PortValue85_1_1, case3PortValue85_1_2, case3PortValue85_1_3, case3PortValue85_1_4, case3PortValue85_1_5, case3PortValue85_1_6, case3PortValue85_1_7]
#print axioms case3PortValues85Part1

theorem case3PortKeys85Part1 : case3R85Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R85Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey85_1_0, case3PortKey85_1_1, case3PortKey85_1_2, case3PortKey85_1_3, case3PortKey85_1_4, case3PortKey85_1_5, case3PortKey85_1_6, case3PortKey85_1_7, True.intro⟩
#print axioms case3PortKeys85Part1

private theorem case3PortValue85_2_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 85) case3BEntry214.2)) = true := by decide +kernel

theorem case3PortValue85_2_0 : case3RowOk ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue85_2_0_batch).1))
#print axioms case3PortValue85_2_0

theorem case3PortKey85_2_0 : decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey85_2_0

theorem case3PortValue85_2_1 : case3RowOk ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 85 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue85_2_0_batch).2))
#print axioms case3PortValue85_2_1

theorem case3PortKey85_2_1 : decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey85_2_1

theorem case3PortValues85Part2 : case3R85Part2.all case3RowOk = true := by
  simp only [case3R85Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue85_2_0, case3PortValue85_2_1]
#print axioms case3PortValues85Part2

theorem case3PortKeys85Part2 : case3R85Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R85Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey85_2_0, case3PortKey85_2_1, True.intro⟩
#print axioms case3PortKeys85Part2

theorem case3PortValues85 : case3R85.all case3RowOk = true := by
  simp only [case3R85, List.all_append, Bool.true_and, case3PortValues85Part0, case3PortValues85Part1, case3PortValues85Part2]
#print axioms case3PortValues85

theorem case3PortKeys85 : case3R85.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R85, List.all_append, Bool.true_and, case3PortKeys85Part0, case3PortKeys85Part1, case3PortKeys85Part2]
#print axioms case3PortKeys85

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue86_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry150.2)) && ((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry208.2)))) = true := by decide +kernel

theorem case3PortValue86_0_0 : case3RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).1).1).1))
#print axioms case3PortValue86_0_0

theorem case3PortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey86_0_0

theorem case3PortValue86_0_1 : case3RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).1).1).2))
#print axioms case3PortValue86_0_1

theorem case3PortKey86_0_1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey86_0_1

theorem case3PortValue86_0_2 : case3RowOk ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).1).2).1))
#print axioms case3PortValue86_0_2

theorem case3PortKey86_0_2 : decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey86_0_2

theorem case3PortValue86_0_3 : case3RowOk ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).1).2).2))
#print axioms case3PortValue86_0_3

theorem case3PortKey86_0_3 : decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey86_0_3

theorem case3PortValue86_0_4 : case3RowOk ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).2).1).1))
#print axioms case3PortValue86_0_4

theorem case3PortKey86_0_4 : decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey86_0_4

theorem case3PortValue86_0_5 : case3RowOk ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).2).1).2))
#print axioms case3PortValue86_0_5

theorem case3PortKey86_0_5 : decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey86_0_5

theorem case3PortValue86_0_6 : case3RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).2).2).1))
#print axioms case3PortValue86_0_6

theorem case3PortKey86_0_6 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey86_0_6

theorem case3PortValue86_0_7 : case3RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_0_0_batch).2).2).2))
#print axioms case3PortValue86_0_7

theorem case3PortKey86_0_7 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey86_0_7

theorem case3PortValues86Part0 : case3R86Part0.all case3RowOk = true := by
  simp only [case3R86Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue86_0_0, case3PortValue86_0_1, case3PortValue86_0_2, case3PortValue86_0_3, case3PortValue86_0_4, case3PortValue86_0_5, case3PortValue86_0_6, case3PortValue86_0_7]
#print axioms case3PortValues86Part0

theorem case3PortKeys86Part0 : case3R86Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R86Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey86_0_0, case3PortKey86_0_1, case3PortKey86_0_2, case3PortKey86_0_3, case3PortKey86_0_4, case3PortKey86_0_5, case3PortKey86_0_6, case3PortKey86_0_7, True.intro⟩
#print axioms case3PortKeys86Part0

private theorem case3PortValue86_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry209.2) && ((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry211.2))) && (((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry214.2)) && ((sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 86) case3BEntry217.2)))) = true := by decide +kernel

theorem case3PortValue86_1_0 : case3RowOk ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).1).1))
#print axioms case3PortValue86_1_0

theorem case3PortKey86_1_0 : decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey86_1_0

theorem case3PortValue86_1_1 : case3RowOk ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).1).2).1))
#print axioms case3PortValue86_1_1

theorem case3PortKey86_1_1 : decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey86_1_1

theorem case3PortValue86_1_2 : case3RowOk ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).1).2).2))
#print axioms case3PortValue86_1_2

theorem case3PortKey86_1_2 : decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey86_1_2

theorem case3PortValue86_1_3 : case3RowOk ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).2).1).1))
#print axioms case3PortValue86_1_3

theorem case3PortKey86_1_3 : decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey86_1_3

theorem case3PortValue86_1_4 : case3RowOk ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).2).1).2))
#print axioms case3PortValue86_1_4

theorem case3PortKey86_1_4 : decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey86_1_4

theorem case3PortValue86_1_5 : case3RowOk ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).2).2).1))
#print axioms case3PortValue86_1_5

theorem case3PortKey86_1_5 : decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey86_1_5

theorem case3PortValue86_1_6 : case3RowOk ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 86 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue86_1_0_batch).2).2).2))
#print axioms case3PortValue86_1_6

theorem case3PortKey86_1_6 : decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey86_1_6

theorem case3PortValues86Part1 : case3R86Part1.all case3RowOk = true := by
  simp only [case3R86Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue86_1_0, case3PortValue86_1_1, case3PortValue86_1_2, case3PortValue86_1_3, case3PortValue86_1_4, case3PortValue86_1_5, case3PortValue86_1_6]
#print axioms case3PortValues86Part1

theorem case3PortKeys86Part1 : case3R86Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R86Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey86_1_0, case3PortKey86_1_1, case3PortKey86_1_2, case3PortKey86_1_3, case3PortKey86_1_4, case3PortKey86_1_5, case3PortKey86_1_6, True.intro⟩
#print axioms case3PortKeys86Part1

theorem case3PortValues86 : case3R86.all case3RowOk = true := by
  simp only [case3R86, List.all_append, Bool.true_and, case3PortValues86Part0, case3PortValues86Part1]
#print axioms case3PortValues86

theorem case3PortKeys86 : case3R86.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R86, List.all_append, Bool.true_and, case3PortKeys86Part0, case3PortKeys86Part1]
#print axioms case3PortKeys86

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue87_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry208.2))) && (((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry210.2)) && ((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry212.2)))) = true := by decide +kernel

theorem case3PortValue87_0_0 : case3RowOk ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).1).1).1))
#print axioms case3PortValue87_0_0

theorem case3PortKey87_0_0 : decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey87_0_0

theorem case3PortValue87_0_1 : case3RowOk ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).1).1).2))
#print axioms case3PortValue87_0_1

theorem case3PortKey87_0_1 : decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey87_0_1

theorem case3PortValue87_0_2 : case3RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).1).2).1))
#print axioms case3PortValue87_0_2

theorem case3PortKey87_0_2 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey87_0_2

theorem case3PortValue87_0_3 : case3RowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).1).2).2))
#print axioms case3PortValue87_0_3

theorem case3PortKey87_0_3 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey87_0_3

theorem case3PortValue87_0_4 : case3RowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).2).1).1))
#print axioms case3PortValue87_0_4

theorem case3PortKey87_0_4 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey87_0_4

theorem case3PortValue87_0_5 : case3RowOk ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).2).1).2))
#print axioms case3PortValue87_0_5

theorem case3PortKey87_0_5 : decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey87_0_5

theorem case3PortValue87_0_6 : case3RowOk ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).2).2).1))
#print axioms case3PortValue87_0_6

theorem case3PortKey87_0_6 : decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey87_0_6

theorem case3PortValue87_0_7 : case3RowOk ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_0_0_batch).2).2).2))
#print axioms case3PortValue87_0_7

theorem case3PortKey87_0_7 : decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey87_0_7

theorem case3PortValues87Part0 : case3R87Part0.all case3RowOk = true := by
  simp only [case3R87Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue87_0_0, case3PortValue87_0_1, case3PortValue87_0_2, case3PortValue87_0_3, case3PortValue87_0_4, case3PortValue87_0_5, case3PortValue87_0_6, case3PortValue87_0_7]
#print axioms case3PortValues87Part0

theorem case3PortKeys87Part0 : case3R87Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R87Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey87_0_0, case3PortKey87_0_1, case3PortKey87_0_2, case3PortKey87_0_3, case3PortKey87_0_4, case3PortKey87_0_5, case3PortKey87_0_6, case3PortKey87_0_7, True.intro⟩
#print axioms case3PortKeys87Part0

private theorem case3PortValue87_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry213.2) && ((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry215.2))) && ((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry216.2) && ((sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 87) case3BEntry218.2)))) = true := by decide +kernel

theorem case3PortValue87_1_0 : case3RowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue87_1_0_batch).1).1))
#print axioms case3PortValue87_1_0

theorem case3PortKey87_1_0 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey87_1_0

theorem case3PortValue87_1_1 : case3RowOk ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_1_0_batch).1).2).1))
#print axioms case3PortValue87_1_1

theorem case3PortKey87_1_1 : decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey87_1_1

theorem case3PortValue87_1_2 : case3RowOk ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_1_0_batch).1).2).2))
#print axioms case3PortValue87_1_2

theorem case3PortKey87_1_2 : decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey87_1_2

theorem case3PortValue87_1_3 : case3RowOk ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue87_1_0_batch).2).1))
#print axioms case3PortValue87_1_3

theorem case3PortKey87_1_3 : decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey87_1_3

theorem case3PortValue87_1_4 : case3RowOk ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_1_0_batch).2).2).1))
#print axioms case3PortValue87_1_4

theorem case3PortKey87_1_4 : decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey87_1_4

theorem case3PortValue87_1_5 : case3RowOk ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 87 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue87_1_0_batch).2).2).2))
#print axioms case3PortValue87_1_5

theorem case3PortKey87_1_5 : decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey87_1_5

theorem case3PortValues87Part1 : case3R87Part1.all case3RowOk = true := by
  simp only [case3R87Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue87_1_0, case3PortValue87_1_1, case3PortValue87_1_2, case3PortValue87_1_3, case3PortValue87_1_4, case3PortValue87_1_5]
#print axioms case3PortValues87Part1

theorem case3PortKeys87Part1 : case3R87Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R87Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey87_1_0, case3PortKey87_1_1, case3PortKey87_1_2, case3PortKey87_1_3, case3PortKey87_1_4, case3PortKey87_1_5, True.intro⟩
#print axioms case3PortKeys87Part1

theorem case3PortValues87 : case3R87.all case3RowOk = true := by
  simp only [case3R87, List.all_append, Bool.true_and, case3PortValues87Part0, case3PortValues87Part1]
#print axioms case3PortValues87

theorem case3PortKeys87 : case3R87.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R87, List.all_append, Bool.true_and, case3PortKeys87Part0, case3PortKeys87Part1]
#print axioms case3PortKeys87

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue88_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue88_0_0 : case3RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).1).1).1))
#print axioms case3PortValue88_0_0

theorem case3PortKey88_0_0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey88_0_0

theorem case3PortValue88_0_1 : case3RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).1).1).2))
#print axioms case3PortValue88_0_1

theorem case3PortKey88_0_1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey88_0_1

theorem case3PortValue88_0_2 : case3RowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).1).2).1))
#print axioms case3PortValue88_0_2

theorem case3PortKey88_0_2 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey88_0_2

theorem case3PortValue88_0_3 : case3RowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).1).2).2))
#print axioms case3PortValue88_0_3

theorem case3PortKey88_0_3 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey88_0_3

theorem case3PortValue88_0_4 : case3RowOk ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).2).1).1))
#print axioms case3PortValue88_0_4

theorem case3PortKey88_0_4 : decide (((88,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey88_0_4

theorem case3PortValue88_0_5 : case3RowOk ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).2).1).2))
#print axioms case3PortValue88_0_5

theorem case3PortKey88_0_5 : decide (((88,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey88_0_5

theorem case3PortValue88_0_6 : case3RowOk ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).2).2).1))
#print axioms case3PortValue88_0_6

theorem case3PortKey88_0_6 : decide (((88,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey88_0_6

theorem case3PortValue88_0_7 : case3RowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_0_0_batch).2).2).2))
#print axioms case3PortValue88_0_7

theorem case3PortKey88_0_7 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey88_0_7

theorem case3PortValues88Part0 : case3R88Part0.all case3RowOk = true := by
  simp only [case3R88Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue88_0_0, case3PortValue88_0_1, case3PortValue88_0_2, case3PortValue88_0_3, case3PortValue88_0_4, case3PortValue88_0_5, case3PortValue88_0_6, case3PortValue88_0_7]
#print axioms case3PortValues88Part0

theorem case3PortKeys88Part0 : case3R88Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R88Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey88_0_0, case3PortKey88_0_1, case3PortKey88_0_2, case3PortKey88_0_3, case3PortKey88_0_4, case3PortKey88_0_5, case3PortKey88_0_6, case3PortKey88_0_7, True.intro⟩
#print axioms case3PortKeys88Part0

private theorem case3PortValue88_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry215.2)) && ((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry216.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry222.2))) && (((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry218.2)) && ((sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry224.2)))) = true := by decide +kernel

theorem case3PortValue88_1_0 : case3RowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).1).1).1))
#print axioms case3PortValue88_1_0

theorem case3PortKey88_1_0 : decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey88_1_0

theorem case3PortValue88_1_1 : case3RowOk ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).1).1).2))
#print axioms case3PortValue88_1_1

theorem case3PortKey88_1_1 : decide (((88,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey88_1_1

theorem case3PortValue88_1_2 : case3RowOk ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).1).2).1))
#print axioms case3PortValue88_1_2

theorem case3PortKey88_1_2 : decide (((88,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey88_1_2

theorem case3PortValue88_1_3 : case3RowOk ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).1).2).2))
#print axioms case3PortValue88_1_3

theorem case3PortKey88_1_3 : decide (((88,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey88_1_3

theorem case3PortValue88_1_4 : case3RowOk ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).2).1).1))
#print axioms case3PortValue88_1_4

theorem case3PortKey88_1_4 : decide (((88,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey88_1_4

theorem case3PortValue88_1_5 : case3RowOk ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).2).1).2))
#print axioms case3PortValue88_1_5

theorem case3PortKey88_1_5 : decide (((88,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey88_1_5

theorem case3PortValue88_1_6 : case3RowOk ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).2).2).1))
#print axioms case3PortValue88_1_6

theorem case3PortKey88_1_6 : decide (((88,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey88_1_6

theorem case3PortValue88_1_7 : case3RowOk ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue88_1_0_batch).2).2).2))
#print axioms case3PortValue88_1_7

theorem case3PortKey88_1_7 : decide (((88,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey88_1_7

theorem case3PortValues88Part1 : case3R88Part1.all case3RowOk = true := by
  simp only [case3R88Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue88_1_0, case3PortValue88_1_1, case3PortValue88_1_2, case3PortValue88_1_3, case3PortValue88_1_4, case3PortValue88_1_5, case3PortValue88_1_6, case3PortValue88_1_7]
#print axioms case3PortValues88Part1

theorem case3PortKeys88Part1 : case3R88Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R88Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey88_1_0, case3PortKey88_1_1, case3PortKey88_1_2, case3PortKey88_1_3, case3PortKey88_1_4, case3PortKey88_1_5, case3PortKey88_1_6, case3PortKey88_1_7, True.intro⟩
#print axioms case3PortKeys88Part1

private theorem case3PortValue88_2_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 88) case3BEntry238.2) = true := by decide +kernel

theorem case3PortValue88_2_0 : case3RowOk ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 88 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero case3PortValue88_2_0_batch))
#print axioms case3PortValue88_2_0

theorem case3PortKey88_2_0 : decide (((88,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey88_2_0

theorem case3PortValues88Part2 : case3R88Part2.all case3RowOk = true := by
  simp only [case3R88Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue88_2_0]
#print axioms case3PortValues88Part2

theorem case3PortKeys88Part2 : case3R88Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R88Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey88_2_0, True.intro⟩
#print axioms case3PortKeys88Part2

theorem case3PortValues88 : case3R88.all case3RowOk = true := by
  simp only [case3R88, List.all_append, Bool.true_and, case3PortValues88Part0, case3PortValues88Part1, case3PortValues88Part2]
#print axioms case3PortValues88

theorem case3PortKeys88 : case3R88.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R88, List.all_append, Bool.true_and, case3PortKeys88Part0, case3PortKeys88Part1, case3PortKeys88Part2]
#print axioms case3PortKeys88

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue89_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry227.2)))) = true := by decide +kernel

theorem case3PortValue89_0_0 : case3RowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).1).1).1))
#print axioms case3PortValue89_0_0

theorem case3PortKey89_0_0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey89_0_0

theorem case3PortValue89_0_1 : case3RowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).1).1).2))
#print axioms case3PortValue89_0_1

theorem case3PortKey89_0_1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey89_0_1

theorem case3PortValue89_0_2 : case3RowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).1).2).1))
#print axioms case3PortValue89_0_2

theorem case3PortKey89_0_2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey89_0_2

theorem case3PortValue89_0_3 : case3RowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).1).2).2))
#print axioms case3PortValue89_0_3

theorem case3PortKey89_0_3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey89_0_3

theorem case3PortValue89_0_4 : case3RowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).2).1).1))
#print axioms case3PortValue89_0_4

theorem case3PortKey89_0_4 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey89_0_4

theorem case3PortValue89_0_5 : case3RowOk ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).2).1).2))
#print axioms case3PortValue89_0_5

theorem case3PortKey89_0_5 : decide (((89,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey89_0_5

theorem case3PortValue89_0_6 : case3RowOk ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).2).2).1))
#print axioms case3PortValue89_0_6

theorem case3PortKey89_0_6 : decide (((89,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey89_0_6

theorem case3PortValue89_0_7 : case3RowOk ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry227 case3PortBLookup227 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_0_0_batch).2).2).2))
#print axioms case3PortValue89_0_7

theorem case3PortKey89_0_7 : decide (((89,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey89_0_7

theorem case3PortValues89Part0 : case3R89Part0.all case3RowOk = true := by
  simp only [case3R89Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue89_0_0, case3PortValue89_0_1, case3PortValue89_0_2, case3PortValue89_0_3, case3PortValue89_0_4, case3PortValue89_0_5, case3PortValue89_0_6, case3PortValue89_0_7]
#print axioms case3PortValues89Part0

theorem case3PortKeys89Part0 : case3R89Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R89Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey89_0_0, case3PortKey89_0_1, case3PortKey89_0_2, case3PortKey89_0_3, case3PortKey89_0_4, case3PortKey89_0_5, case3PortKey89_0_6, case3PortKey89_0_7, True.intro⟩
#print axioms case3PortKeys89Part0

private theorem case3PortValue89_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry214.2)) && ((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry216.2))) && (((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry222.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry228.2)) && ((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry218.2)))) = true := by decide +kernel

theorem case3PortValue89_1_0 : case3RowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).1).1).1))
#print axioms case3PortValue89_1_0

theorem case3PortKey89_1_0 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey89_1_0

theorem case3PortValue89_1_1 : case3RowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).1).1).2))
#print axioms case3PortValue89_1_1

theorem case3PortKey89_1_1 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey89_1_1

theorem case3PortValue89_1_2 : case3RowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).1).2).1))
#print axioms case3PortValue89_1_2

theorem case3PortKey89_1_2 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey89_1_2

theorem case3PortValue89_1_3 : case3RowOk ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).1).2).2))
#print axioms case3PortValue89_1_3

theorem case3PortKey89_1_3 : decide (((89,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey89_1_3

theorem case3PortValue89_1_4 : case3RowOk ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).2).1).1))
#print axioms case3PortValue89_1_4

theorem case3PortKey89_1_4 : decide (((89,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey89_1_4

theorem case3PortValue89_1_5 : case3RowOk ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry228 case3PortBLookup228 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).2).1).2))
#print axioms case3PortValue89_1_5

theorem case3PortKey89_1_5 : decide (((89,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey89_1_5

theorem case3PortValue89_1_6 : case3RowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).2).2).1))
#print axioms case3PortValue89_1_6

theorem case3PortKey89_1_6 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey89_1_6

theorem case3PortValue89_1_7 : case3RowOk ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_1_0_batch).2).2).2))
#print axioms case3PortValue89_1_7

theorem case3PortKey89_1_7 : decide (((89,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey89_1_7

theorem case3PortValues89Part1 : case3R89Part1.all case3RowOk = true := by
  simp only [case3R89Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue89_1_0, case3PortValue89_1_1, case3PortValue89_1_2, case3PortValue89_1_3, case3PortValue89_1_4, case3PortValue89_1_5, case3PortValue89_1_6, case3PortValue89_1_7]
#print axioms case3PortValues89Part1

theorem case3PortKeys89Part1 : case3R89Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R89Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey89_1_0, case3PortKey89_1_1, case3PortKey89_1_2, case3PortKey89_1_3, case3PortKey89_1_4, case3PortKey89_1_5, case3PortKey89_1_6, case3PortKey89_1_7, True.intro⟩
#print axioms case3PortKeys89Part1

private theorem case3PortValue89_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry229.2)) && ((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry224.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry230.2))) && (((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry238.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry239.2)) && ((sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry249.2) && (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry251.2)))) = true := by decide +kernel

theorem case3PortValue89_2_0 : case3RowOk ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).1).1).1))
#print axioms case3PortValue89_2_0

theorem case3PortKey89_2_0 : decide (((89,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey89_2_0

theorem case3PortValue89_2_1 : case3RowOk ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry229 case3PortBLookup229 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).1).1).2))
#print axioms case3PortValue89_2_1

theorem case3PortKey89_2_1 : decide (((89,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey89_2_1

theorem case3PortValue89_2_2 : case3RowOk ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).1).2).1))
#print axioms case3PortValue89_2_2

theorem case3PortKey89_2_2 : decide (((89,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey89_2_2

theorem case3PortValue89_2_3 : case3RowOk ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry230 case3PortBLookup230 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).1).2).2))
#print axioms case3PortValue89_2_3

theorem case3PortKey89_2_3 : decide (((89,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey89_2_3

theorem case3PortValue89_2_4 : case3RowOk ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).2).1).1))
#print axioms case3PortValue89_2_4

theorem case3PortKey89_2_4 : decide (((89,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey89_2_4

theorem case3PortValue89_2_5 : case3RowOk ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry239 case3PortBLookup239 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).2).1).2))
#print axioms case3PortValue89_2_5

theorem case3PortKey89_2_5 : decide (((89,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey89_2_5

theorem case3PortValue89_2_6 : case3RowOk ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry249 case3PortBLookup249 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).2).2).1))
#print axioms case3PortValue89_2_6

theorem case3PortKey89_2_6 : decide (((89,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem249)
#print axioms case3PortKey89_2_6

theorem case3PortValue89_2_7 : case3RowOk ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry251 case3PortBLookup251 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue89_2_0_batch).2).2).2))
#print axioms case3PortValue89_2_7

theorem case3PortKey89_2_7 : decide (((89,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem251)
#print axioms case3PortKey89_2_7

theorem case3PortValues89Part2 : case3R89Part2.all case3RowOk = true := by
  simp only [case3R89Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue89_2_0, case3PortValue89_2_1, case3PortValue89_2_2, case3PortValue89_2_3, case3PortValue89_2_4, case3PortValue89_2_5, case3PortValue89_2_6, case3PortValue89_2_7]
#print axioms case3PortValues89Part2

theorem case3PortKeys89Part2 : case3R89Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R89Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey89_2_0, case3PortKey89_2_1, case3PortKey89_2_2, case3PortKey89_2_3, case3PortKey89_2_4, case3PortKey89_2_5, case3PortKey89_2_6, case3PortKey89_2_7, True.intro⟩
#print axioms case3PortKeys89Part2

private theorem case3PortValue89_3_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 89) case3BEntry219.2) = true := by decide +kernel

theorem case3PortValue89_3_0 : case3RowOk ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 89 case3BEntry219 case3PortBLookup219 (decide_eq_true (sparseRow_zero case3PortValue89_3_0_batch))
#print axioms case3PortValue89_3_0

theorem case3PortKey89_3_0 : decide (((89,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey89_3_0

theorem case3PortValues89Part3 : case3R89Part3.all case3RowOk = true := by
  simp only [case3R89Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue89_3_0]
#print axioms case3PortValues89Part3

theorem case3PortKeys89Part3 : case3R89Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R89Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey89_3_0, True.intro⟩
#print axioms case3PortKeys89Part3

theorem case3PortValues89 : case3R89.all case3RowOk = true := by
  simp only [case3R89, List.all_append, Bool.true_and, case3PortValues89Part0, case3PortValues89Part1, case3PortValues89Part2, case3PortValues89Part3]
#print axioms case3PortValues89

theorem case3PortKeys89 : case3R89.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R89, List.all_append, Bool.true_and, case3PortKeys89Part0, case3PortKeys89Part1, case3PortKeys89Part2, case3PortKeys89Part3]
#print axioms case3PortKeys89

end Conjectures.Erdos.P931.FourThree
