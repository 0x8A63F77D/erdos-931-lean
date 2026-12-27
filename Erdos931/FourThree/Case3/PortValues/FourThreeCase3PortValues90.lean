module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue90_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry144.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry149.2)))) = true := by decide +kernel

theorem case3PortValue90_0_0 : case3RowOk ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).1).1).1))
#print axioms case3PortValue90_0_0

theorem case3PortKey90_0_0 : decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey90_0_0

theorem case3PortValue90_0_1 : case3RowOk ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).1).1).2))
#print axioms case3PortValue90_0_1

theorem case3PortKey90_0_1 : decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey90_0_1

theorem case3PortValue90_0_2 : case3RowOk ((90,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).1).2).1))
#print axioms case3PortValue90_0_2

theorem case3PortKey90_0_2 : decide (((90,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey90_0_2

theorem case3PortValue90_0_3 : case3RowOk ((90,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).1).2).2))
#print axioms case3PortValue90_0_3

theorem case3PortKey90_0_3 : decide (((90,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey90_0_3

theorem case3PortValue90_0_4 : case3RowOk ((90,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).2).1).1))
#print axioms case3PortValue90_0_4

theorem case3PortKey90_0_4 : decide (((90,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey90_0_4

theorem case3PortValue90_0_5 : case3RowOk ((90,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).2).1).2))
#print axioms case3PortValue90_0_5

theorem case3PortKey90_0_5 : decide (((90,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey90_0_5

theorem case3PortValue90_0_6 : case3RowOk ((90,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry144 case3PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).2).2).1))
#print axioms case3PortValue90_0_6

theorem case3PortKey90_0_6 : decide (((90,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey90_0_6

theorem case3PortValue90_0_7 : case3RowOk ((90,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_0_0_batch).2).2).2))
#print axioms case3PortValue90_0_7

theorem case3PortKey90_0_7 : decide (((90,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey90_0_7

theorem case3PortValues90Part0 : case3R90Part0.all case3RowOk = true := by
  simp only [case3R90Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue90_0_0, case3PortValue90_0_1, case3PortValue90_0_2, case3PortValue90_0_3, case3PortValue90_0_4, case3PortValue90_0_5, case3PortValue90_0_6, case3PortValue90_0_7]
#print axioms case3PortValues90Part0

theorem case3PortKeys90Part0 : case3R90Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R90Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey90_0_0, case3PortKey90_0_1, case3PortKey90_0_2, case3PortKey90_0_3, case3PortKey90_0_4, case3PortKey90_0_5, case3PortKey90_0_6, case3PortKey90_0_7, True.intro⟩
#print axioms case3PortKeys90Part0

private theorem case3PortValue90_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry150.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry151.2)) && ((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry152.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry153.2))) && (((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry159.2)) && ((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry160.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry165.2)))) = true := by decide +kernel

theorem case3PortValue90_1_0 : case3RowOk ((90,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).1).1).1))
#print axioms case3PortValue90_1_0

theorem case3PortKey90_1_0 : decide (((90,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey90_1_0

theorem case3PortValue90_1_1 : case3RowOk ((90,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).1).1).2))
#print axioms case3PortValue90_1_1

theorem case3PortKey90_1_1 : decide (((90,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey90_1_1

theorem case3PortValue90_1_2 : case3RowOk ((90,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).1).2).1))
#print axioms case3PortValue90_1_2

theorem case3PortKey90_1_2 : decide (((90,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey90_1_2

theorem case3PortValue90_1_3 : case3RowOk ((90,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry153 case3PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).1).2).2))
#print axioms case3PortValue90_1_3

theorem case3PortKey90_1_3 : decide (((90,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey90_1_3

theorem case3PortValue90_1_4 : case3RowOk ((90,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).2).1).1))
#print axioms case3PortValue90_1_4

theorem case3PortKey90_1_4 : decide (((90,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey90_1_4

theorem case3PortValue90_1_5 : case3RowOk ((90,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).2).1).2))
#print axioms case3PortValue90_1_5

theorem case3PortKey90_1_5 : decide (((90,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey90_1_5

theorem case3PortValue90_1_6 : case3RowOk ((90,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry160 case3PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).2).2).1))
#print axioms case3PortValue90_1_6

theorem case3PortKey90_1_6 : decide (((90,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey90_1_6

theorem case3PortValue90_1_7 : case3RowOk ((90,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry165 case3PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue90_1_0_batch).2).2).2))
#print axioms case3PortValue90_1_7

theorem case3PortKey90_1_7 : decide (((90,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey90_1_7

theorem case3PortValues90Part1 : case3R90Part1.all case3RowOk = true := by
  simp only [case3R90Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue90_1_0, case3PortValue90_1_1, case3PortValue90_1_2, case3PortValue90_1_3, case3PortValue90_1_4, case3PortValue90_1_5, case3PortValue90_1_6, case3PortValue90_1_7]
#print axioms case3PortValues90Part1

theorem case3PortKeys90Part1 : case3R90Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R90Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey90_1_0, case3PortKey90_1_1, case3PortKey90_1_2, case3PortKey90_1_3, case3PortKey90_1_4, case3PortKey90_1_5, case3PortKey90_1_6, case3PortKey90_1_7, True.intro⟩
#print axioms case3PortKeys90Part1

private theorem case3PortValue90_2_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry174.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry175.2)) && ((sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 90) case3BEntry208.2))) = true := by decide +kernel

theorem case3PortValue90_2_0 : case3RowOk ((90,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry174 case3PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue90_2_0_batch).1).1))
#print axioms case3PortValue90_2_0

theorem case3PortKey90_2_0 : decide (((90,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey90_2_0

theorem case3PortValue90_2_1 : case3RowOk ((90,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry175 case3PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue90_2_0_batch).1).2))
#print axioms case3PortValue90_2_1

theorem case3PortKey90_2_1 : decide (((90,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey90_2_1

theorem case3PortValue90_2_2 : case3RowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue90_2_0_batch).2).1))
#print axioms case3PortValue90_2_2

theorem case3PortKey90_2_2 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey90_2_2

theorem case3PortValue90_2_3 : case3RowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 90 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue90_2_0_batch).2).2))
#print axioms case3PortValue90_2_3

theorem case3PortKey90_2_3 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey90_2_3

theorem case3PortValues90Part2 : case3R90Part2.all case3RowOk = true := by
  simp only [case3R90Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue90_2_0, case3PortValue90_2_1, case3PortValue90_2_2, case3PortValue90_2_3]
#print axioms case3PortValues90Part2

theorem case3PortKeys90Part2 : case3R90Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R90Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey90_2_0, case3PortKey90_2_1, case3PortKey90_2_2, case3PortKey90_2_3, True.intro⟩
#print axioms case3PortKeys90Part2

theorem case3PortValues90 : case3R90.all case3RowOk = true := by
  simp only [case3R90, List.all_append, Bool.true_and, case3PortValues90Part0, case3PortValues90Part1, case3PortValues90Part2]
#print axioms case3PortValues90

theorem case3PortKeys90 : case3R90.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R90, List.all_append, Bool.true_and, case3PortKeys90Part0, case3PortKeys90Part1, case3PortKeys90Part2]
#print axioms case3PortKeys90

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue91_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry149.2)) && ((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry150.2) && (sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry151.2)))) = true := by decide +kernel

theorem case3PortValue91_0_0 : case3RowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).1).1).1))
#print axioms case3PortValue91_0_0

theorem case3PortKey91_0_0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey91_0_0

theorem case3PortValue91_0_1 : case3RowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).1).1).2))
#print axioms case3PortValue91_0_1

theorem case3PortKey91_0_1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey91_0_1

theorem case3PortValue91_0_2 : case3RowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).1).2).1))
#print axioms case3PortValue91_0_2

theorem case3PortKey91_0_2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey91_0_2

theorem case3PortValue91_0_3 : case3RowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).1).2).2))
#print axioms case3PortValue91_0_3

theorem case3PortKey91_0_3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey91_0_3

theorem case3PortValue91_0_4 : case3RowOk ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).2).1).1))
#print axioms case3PortValue91_0_4

theorem case3PortKey91_0_4 : decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey91_0_4

theorem case3PortValue91_0_5 : case3RowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).2).1).2))
#print axioms case3PortValue91_0_5

theorem case3PortKey91_0_5 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey91_0_5

theorem case3PortValue91_0_6 : case3RowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).2).2).1))
#print axioms case3PortValue91_0_6

theorem case3PortKey91_0_6 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey91_0_6

theorem case3PortValue91_0_7 : case3RowOk ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_0_0_batch).2).2).2))
#print axioms case3PortValue91_0_7

theorem case3PortKey91_0_7 : decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey91_0_7

theorem case3PortValues91Part0 : case3R91Part0.all case3RowOk = true := by
  simp only [case3R91Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue91_0_0, case3PortValue91_0_1, case3PortValue91_0_2, case3PortValue91_0_3, case3PortValue91_0_4, case3PortValue91_0_5, case3PortValue91_0_6, case3PortValue91_0_7]
#print axioms case3PortValues91Part0

theorem case3PortKeys91Part0 : case3R91Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R91Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey91_0_0, case3PortKey91_0_1, case3PortKey91_0_2, case3PortKey91_0_3, case3PortKey91_0_4, case3PortKey91_0_5, case3PortKey91_0_6, case3PortKey91_0_7, True.intro⟩
#print axioms case3PortKeys91Part0

private theorem case3PortValue91_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry158.2) && (sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry208.2) && ((sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 91) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue91_1_0 : case3RowOk ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue91_1_0_batch).1).1))
#print axioms case3PortValue91_1_0

theorem case3PortKey91_1_0 : decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey91_1_0

theorem case3PortValue91_1_1 : case3RowOk ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue91_1_0_batch).1).2))
#print axioms case3PortValue91_1_1

theorem case3PortKey91_1_1 : decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey91_1_1

theorem case3PortValue91_1_2 : case3RowOk ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue91_1_0_batch).2).1))
#print axioms case3PortValue91_1_2

theorem case3PortKey91_1_2 : decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey91_1_2

theorem case3PortValue91_1_3 : case3RowOk ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_1_0_batch).2).2).1))
#print axioms case3PortValue91_1_3

theorem case3PortKey91_1_3 : decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey91_1_3

theorem case3PortValue91_1_4 : case3RowOk ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 91 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue91_1_0_batch).2).2).2))
#print axioms case3PortValue91_1_4

theorem case3PortKey91_1_4 : decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey91_1_4

theorem case3PortValues91Part1 : case3R91Part1.all case3RowOk = true := by
  simp only [case3R91Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue91_1_0, case3PortValue91_1_1, case3PortValue91_1_2, case3PortValue91_1_3, case3PortValue91_1_4]
#print axioms case3PortValues91Part1

theorem case3PortKeys91Part1 : case3R91Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R91Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey91_1_0, case3PortKey91_1_1, case3PortKey91_1_2, case3PortKey91_1_3, case3PortKey91_1_4, True.intro⟩
#print axioms case3PortKeys91Part1

theorem case3PortValues91 : case3R91.all case3RowOk = true := by
  simp only [case3R91, List.all_append, Bool.true_and, case3PortValues91Part0, case3PortValues91Part1]
#print axioms case3PortValues91

theorem case3PortKeys91 : case3R91.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R91, List.all_append, Bool.true_and, case3PortKeys91Part0, case3PortKeys91Part1]
#print axioms case3PortKeys91

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue92_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry149.2))) && (((sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry210.2)))) = true := by decide +kernel

theorem case3PortValue92_0_0 : case3RowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).1).1).1))
#print axioms case3PortValue92_0_0

theorem case3PortKey92_0_0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey92_0_0

theorem case3PortValue92_0_1 : case3RowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).1).1).2))
#print axioms case3PortValue92_0_1

theorem case3PortKey92_0_1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey92_0_1

theorem case3PortValue92_0_2 : case3RowOk ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).1).2).1))
#print axioms case3PortValue92_0_2

theorem case3PortKey92_0_2 : decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey92_0_2

theorem case3PortValue92_0_3 : case3RowOk ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).1).2).2))
#print axioms case3PortValue92_0_3

theorem case3PortKey92_0_3 : decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey92_0_3

theorem case3PortValue92_0_4 : case3RowOk ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).2).1).1))
#print axioms case3PortValue92_0_4

theorem case3PortKey92_0_4 : decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey92_0_4

theorem case3PortValue92_0_5 : case3RowOk ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).2).1).2))
#print axioms case3PortValue92_0_5

theorem case3PortKey92_0_5 : decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey92_0_5

theorem case3PortValue92_0_6 : case3RowOk ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).2).2).1))
#print axioms case3PortValue92_0_6

theorem case3PortKey92_0_6 : decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey92_0_6

theorem case3PortValue92_0_7 : case3RowOk ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue92_0_0_batch).2).2).2))
#print axioms case3PortValue92_0_7

theorem case3PortKey92_0_7 : decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey92_0_7

theorem case3PortValues92Part0 : case3R92Part0.all case3RowOk = true := by
  simp only [case3R92Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue92_0_0, case3PortValue92_0_1, case3PortValue92_0_2, case3PortValue92_0_3, case3PortValue92_0_4, case3PortValue92_0_5, case3PortValue92_0_6, case3PortValue92_0_7]
#print axioms case3PortValues92Part0

theorem case3PortKeys92Part0 : case3R92Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R92Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey92_0_0, case3PortKey92_0_1, case3PortKey92_0_2, case3PortKey92_0_3, case3PortKey92_0_4, case3PortKey92_0_5, case3PortKey92_0_6, case3PortKey92_0_7, True.intro⟩
#print axioms case3PortKeys92Part0

private theorem case3PortValue92_1_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 92) case3BEntry214.2)) = true := by decide +kernel

theorem case3PortValue92_1_0 : case3RowOk ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue92_1_0_batch).1))
#print axioms case3PortValue92_1_0

theorem case3PortKey92_1_0 : decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey92_1_0

theorem case3PortValue92_1_1 : case3RowOk ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 92 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue92_1_0_batch).2))
#print axioms case3PortValue92_1_1

theorem case3PortKey92_1_1 : decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey92_1_1

theorem case3PortValues92Part1 : case3R92Part1.all case3RowOk = true := by
  simp only [case3R92Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue92_1_0, case3PortValue92_1_1]
#print axioms case3PortValues92Part1

theorem case3PortKeys92Part1 : case3R92Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R92Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey92_1_0, case3PortKey92_1_1, True.intro⟩
#print axioms case3PortKeys92Part1

theorem case3PortValues92 : case3R92.all case3RowOk = true := by
  simp only [case3R92, List.all_append, Bool.true_and, case3PortValues92Part0, case3PortValues92Part1]
#print axioms case3PortValues92

theorem case3PortKeys92 : case3R92.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R92, List.all_append, Bool.true_and, case3PortKeys92Part0, case3PortKeys92Part1]
#print axioms case3PortKeys92

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue93_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry207.2)) && ((sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry209.2))) && (((sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry210.2) && (sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry211.2)) && ((sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue93_0_0 : case3RowOk ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).1).1).1))
#print axioms case3PortValue93_0_0

theorem case3PortKey93_0_0 : decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey93_0_0

theorem case3PortValue93_0_1 : case3RowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).1).1).2))
#print axioms case3PortValue93_0_1

theorem case3PortKey93_0_1 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey93_0_1

theorem case3PortValue93_0_2 : case3RowOk ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).1).2).1))
#print axioms case3PortValue93_0_2

theorem case3PortKey93_0_2 : decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey93_0_2

theorem case3PortValue93_0_3 : case3RowOk ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).1).2).2))
#print axioms case3PortValue93_0_3

theorem case3PortKey93_0_3 : decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey93_0_3

theorem case3PortValue93_0_4 : case3RowOk ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).2).1).1))
#print axioms case3PortValue93_0_4

theorem case3PortKey93_0_4 : decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey93_0_4

theorem case3PortValue93_0_5 : case3RowOk ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).2).1).2))
#print axioms case3PortValue93_0_5

theorem case3PortKey93_0_5 : decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey93_0_5

theorem case3PortValue93_0_6 : case3RowOk ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).2).2).1))
#print axioms case3PortValue93_0_6

theorem case3PortKey93_0_6 : decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey93_0_6

theorem case3PortValue93_0_7 : case3RowOk ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue93_0_0_batch).2).2).2))
#print axioms case3PortValue93_0_7

theorem case3PortKey93_0_7 : decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey93_0_7

theorem case3PortValues93Part0 : case3R93Part0.all case3RowOk = true := by
  simp only [case3R93Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue93_0_0, case3PortValue93_0_1, case3PortValue93_0_2, case3PortValue93_0_3, case3PortValue93_0_4, case3PortValue93_0_5, case3PortValue93_0_6, case3PortValue93_0_7]
#print axioms case3PortValues93Part0

theorem case3PortKeys93Part0 : case3R93Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R93Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey93_0_0, case3PortKey93_0_1, case3PortKey93_0_2, case3PortKey93_0_3, case3PortKey93_0_4, case3PortKey93_0_5, case3PortKey93_0_6, case3PortKey93_0_7, True.intro⟩
#print axioms case3PortKeys93Part0

private theorem case3PortValue93_1_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 93) case3BEntry217.2)) = true := by decide +kernel

theorem case3PortValue93_1_0 : case3RowOk ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue93_1_0_batch).1))
#print axioms case3PortValue93_1_0

theorem case3PortKey93_1_0 : decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey93_1_0

theorem case3PortValue93_1_1 : case3RowOk ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 93 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue93_1_0_batch).2))
#print axioms case3PortValue93_1_1

theorem case3PortKey93_1_1 : decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey93_1_1

theorem case3PortValues93Part1 : case3R93Part1.all case3RowOk = true := by
  simp only [case3R93Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue93_1_0, case3PortValue93_1_1]
#print axioms case3PortValues93Part1

theorem case3PortKeys93Part1 : case3R93Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R93Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey93_1_0, case3PortKey93_1_1, True.intro⟩
#print axioms case3PortKeys93Part1

theorem case3PortValues93 : case3R93.all case3RowOk = true := by
  simp only [case3R93, List.all_append, Bool.true_and, case3PortValues93Part0, case3PortValues93Part1]
#print axioms case3PortValues93

theorem case3PortKeys93 : case3R93.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R93, List.all_append, Bool.true_and, case3PortKeys93Part0, case3PortKeys93Part1]
#print axioms case3PortKeys93

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue94_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue94_0_0 : case3RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).1).1).1))
#print axioms case3PortValue94_0_0

theorem case3PortKey94_0_0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey94_0_0

theorem case3PortValue94_0_1 : case3RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).1).1).2))
#print axioms case3PortValue94_0_1

theorem case3PortKey94_0_1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey94_0_1

theorem case3PortValue94_0_2 : case3RowOk ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).1).2).1))
#print axioms case3PortValue94_0_2

theorem case3PortKey94_0_2 : decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey94_0_2

theorem case3PortValue94_0_3 : case3RowOk ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).1).2).2))
#print axioms case3PortValue94_0_3

theorem case3PortKey94_0_3 : decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey94_0_3

theorem case3PortValue94_0_4 : case3RowOk ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).2).1).1))
#print axioms case3PortValue94_0_4

theorem case3PortKey94_0_4 : decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey94_0_4

theorem case3PortValue94_0_5 : case3RowOk ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).2).1).2))
#print axioms case3PortValue94_0_5

theorem case3PortKey94_0_5 : decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey94_0_5

theorem case3PortValue94_0_6 : case3RowOk ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).2).2).1))
#print axioms case3PortValue94_0_6

theorem case3PortKey94_0_6 : decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey94_0_6

theorem case3PortValue94_0_7 : case3RowOk ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue94_0_0_batch).2).2).2))
#print axioms case3PortValue94_0_7

theorem case3PortKey94_0_7 : decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey94_0_7

theorem case3PortValues94Part0 : case3R94Part0.all case3RowOk = true := by
  simp only [case3R94Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue94_0_0, case3PortValue94_0_1, case3PortValue94_0_2, case3PortValue94_0_3, case3PortValue94_0_4, case3PortValue94_0_5, case3PortValue94_0_6, case3PortValue94_0_7]
#print axioms case3PortValues94Part0

theorem case3PortKeys94Part0 : case3R94Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R94Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey94_0_0, case3PortKey94_0_1, case3PortKey94_0_2, case3PortKey94_0_3, case3PortKey94_0_4, case3PortKey94_0_5, case3PortKey94_0_6, case3PortKey94_0_7, True.intro⟩
#print axioms case3PortKeys94Part0

private theorem case3PortValue94_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry216.2)) && ((sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 94) case3BEntry218.2))) = true := by decide +kernel

theorem case3PortValue94_1_0 : case3RowOk ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue94_1_0_batch).1).1))
#print axioms case3PortValue94_1_0

theorem case3PortKey94_1_0 : decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey94_1_0

theorem case3PortValue94_1_1 : case3RowOk ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue94_1_0_batch).1).2))
#print axioms case3PortValue94_1_1

theorem case3PortKey94_1_1 : decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey94_1_1

theorem case3PortValue94_1_2 : case3RowOk ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue94_1_0_batch).2).1))
#print axioms case3PortValue94_1_2

theorem case3PortKey94_1_2 : decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey94_1_2

theorem case3PortValue94_1_3 : case3RowOk ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 94 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue94_1_0_batch).2).2))
#print axioms case3PortValue94_1_3

theorem case3PortKey94_1_3 : decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey94_1_3

theorem case3PortValues94Part1 : case3R94Part1.all case3RowOk = true := by
  simp only [case3R94Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue94_1_0, case3PortValue94_1_1, case3PortValue94_1_2, case3PortValue94_1_3]
#print axioms case3PortValues94Part1

theorem case3PortKeys94Part1 : case3R94Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R94Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey94_1_0, case3PortKey94_1_1, case3PortKey94_1_2, case3PortKey94_1_3, True.intro⟩
#print axioms case3PortKeys94Part1

theorem case3PortValues94 : case3R94.all case3RowOk = true := by
  simp only [case3R94, List.all_append, Bool.true_and, case3PortValues94Part0, case3PortValues94Part1]
#print axioms case3PortValues94

theorem case3PortKeys94 : case3R94.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R94, List.all_append, Bool.true_and, case3PortKeys94Part0, case3PortKeys94Part1]
#print axioms case3PortKeys94

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue95_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry221.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue95_0_0 : case3RowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).1).1).1))
#print axioms case3PortValue95_0_0

theorem case3PortKey95_0_0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey95_0_0

theorem case3PortValue95_0_1 : case3RowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).1).1).2))
#print axioms case3PortValue95_0_1

theorem case3PortKey95_0_1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey95_0_1

theorem case3PortValue95_0_2 : case3RowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).1).2).1))
#print axioms case3PortValue95_0_2

theorem case3PortKey95_0_2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey95_0_2

theorem case3PortValue95_0_3 : case3RowOk ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).1).2).2))
#print axioms case3PortValue95_0_3

theorem case3PortKey95_0_3 : decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey95_0_3

theorem case3PortValue95_0_4 : case3RowOk ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).2).1).1))
#print axioms case3PortValue95_0_4

theorem case3PortKey95_0_4 : decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey95_0_4

theorem case3PortValue95_0_5 : case3RowOk ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).2).1).2))
#print axioms case3PortValue95_0_5

theorem case3PortKey95_0_5 : decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey95_0_5

theorem case3PortValue95_0_6 : case3RowOk ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry221 case3PortBLookup221 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).2).2).1))
#print axioms case3PortValue95_0_6

theorem case3PortKey95_0_6 : decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey95_0_6

theorem case3PortValue95_0_7 : case3RowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_0_0_batch).2).2).2))
#print axioms case3PortValue95_0_7

theorem case3PortKey95_0_7 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey95_0_7

theorem case3PortValues95Part0 : case3R95Part0.all case3RowOk = true := by
  simp only [case3R95Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue95_0_0, case3PortValue95_0_1, case3PortValue95_0_2, case3PortValue95_0_3, case3PortValue95_0_4, case3PortValue95_0_5, case3PortValue95_0_6, case3PortValue95_0_7]
#print axioms case3PortValues95Part0

theorem case3PortKeys95Part0 : case3R95Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey95_0_0, case3PortKey95_0_1, case3PortKey95_0_2, case3PortKey95_0_3, case3PortKey95_0_4, case3PortKey95_0_5, case3PortKey95_0_6, case3PortKey95_0_7, True.intro⟩
#print axioms case3PortKeys95Part0

private theorem case3PortValue95_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry215.2)) && ((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry216.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry222.2))) && (((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry217.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry218.2)) && ((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry223.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry224.2)))) = true := by decide +kernel

theorem case3PortValue95_1_0 : case3RowOk ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).1).1).1))
#print axioms case3PortValue95_1_0

theorem case3PortKey95_1_0 : decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey95_1_0

theorem case3PortValue95_1_1 : case3RowOk ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).1).1).2))
#print axioms case3PortValue95_1_1

theorem case3PortKey95_1_1 : decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey95_1_1

theorem case3PortValue95_1_2 : case3RowOk ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).1).2).1))
#print axioms case3PortValue95_1_2

theorem case3PortKey95_1_2 : decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey95_1_2

theorem case3PortValue95_1_3 : case3RowOk ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry222 case3PortBLookup222 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).1).2).2))
#print axioms case3PortValue95_1_3

theorem case3PortKey95_1_3 : decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey95_1_3

theorem case3PortValue95_1_4 : case3RowOk ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).2).1).1))
#print axioms case3PortValue95_1_4

theorem case3PortKey95_1_4 : decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey95_1_4

theorem case3PortValue95_1_5 : case3RowOk ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).2).1).2))
#print axioms case3PortValue95_1_5

theorem case3PortKey95_1_5 : decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey95_1_5

theorem case3PortValue95_1_6 : case3RowOk ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry223 case3PortBLookup223 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).2).2).1))
#print axioms case3PortValue95_1_6

theorem case3PortKey95_1_6 : decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey95_1_6

theorem case3PortValue95_1_7 : case3RowOk ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry224 case3PortBLookup224 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue95_1_0_batch).2).2).2))
#print axioms case3PortValue95_1_7

theorem case3PortKey95_1_7 : decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey95_1_7

theorem case3PortValues95Part1 : case3R95Part1.all case3RowOk = true := by
  simp only [case3R95Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue95_1_0, case3PortValue95_1_1, case3PortValue95_1_2, case3PortValue95_1_3, case3PortValue95_1_4, case3PortValue95_1_5, case3PortValue95_1_6, case3PortValue95_1_7]
#print axioms case3PortValues95Part1

theorem case3PortKeys95Part1 : case3R95Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey95_1_0, case3PortKey95_1_1, case3PortKey95_1_2, case3PortKey95_1_3, case3PortKey95_1_4, case3PortKey95_1_5, case3PortKey95_1_6, case3PortKey95_1_7, True.intro⟩
#print axioms case3PortKeys95Part1

private theorem case3PortValue95_2_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry238.2) && (sparseRow (case3LookupBlock case3BlockCache 95) case3BEntry239.2)) = true := by decide +kernel

theorem case3PortValue95_2_0 : case3RowOk ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue95_2_0_batch).1))
#print axioms case3PortValue95_2_0

theorem case3PortKey95_2_0 : decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey95_2_0

theorem case3PortValue95_2_1 : case3RowOk ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 95 case3BEntry239 case3PortBLookup239 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue95_2_0_batch).2))
#print axioms case3PortValue95_2_1

theorem case3PortKey95_2_1 : decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey95_2_1

theorem case3PortValues95Part2 : case3R95Part2.all case3RowOk = true := by
  simp only [case3R95Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue95_2_0, case3PortValue95_2_1]
#print axioms case3PortValues95Part2

theorem case3PortKeys95Part2 : case3R95Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey95_2_0, case3PortKey95_2_1, True.intro⟩
#print axioms case3PortKeys95Part2

theorem case3PortValues95 : case3R95.all case3RowOk = true := by
  simp only [case3R95, List.all_append, Bool.true_and, case3PortValues95Part0, case3PortValues95Part1, case3PortValues95Part2]
#print axioms case3PortValues95

theorem case3PortKeys95 : case3R95.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95, List.all_append, Bool.true_and, case3PortKeys95Part0, case3PortKeys95Part1, case3PortKeys95Part2]
#print axioms case3PortKeys95

end Conjectures.Erdos.P931.FourThree
