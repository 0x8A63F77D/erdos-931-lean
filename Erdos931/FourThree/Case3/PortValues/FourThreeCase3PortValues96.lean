module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue96_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry142.2) && (sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry143.2)) && ((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry150.2)))) = true := by decide +kernel

theorem case3PortValue96_0_0 : case3RowOk ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).1).1).1))
#print axioms case3PortValue96_0_0

theorem case3PortKey96_0_0 : decide (((96,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey96_0_0

theorem case3PortValue96_0_1 : case3RowOk ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).1).1).2))
#print axioms case3PortValue96_0_1

theorem case3PortKey96_0_1 : decide (((96,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey96_0_1

theorem case3PortValue96_0_2 : case3RowOk ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).1).2).1))
#print axioms case3PortValue96_0_2

theorem case3PortKey96_0_2 : decide (((96,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey96_0_2

theorem case3PortValue96_0_3 : case3RowOk ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).1).2).2))
#print axioms case3PortValue96_0_3

theorem case3PortKey96_0_3 : decide (((96,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey96_0_3

theorem case3PortValue96_0_4 : case3RowOk ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry142 case3PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).2).1).1))
#print axioms case3PortValue96_0_4

theorem case3PortKey96_0_4 : decide (((96,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey96_0_4

theorem case3PortValue96_0_5 : case3RowOk ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry143 case3PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).2).1).2))
#print axioms case3PortValue96_0_5

theorem case3PortKey96_0_5 : decide (((96,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey96_0_5

theorem case3PortValue96_0_6 : case3RowOk ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).2).2).1))
#print axioms case3PortValue96_0_6

theorem case3PortKey96_0_6 : decide (((96,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey96_0_6

theorem case3PortValue96_0_7 : case3RowOk ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_0_0_batch).2).2).2))
#print axioms case3PortValue96_0_7

theorem case3PortKey96_0_7 : decide (((96,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey96_0_7

theorem case3PortValues96Part0 : case3R96Part0.all case3RowOk = true := by
  simp only [case3R96Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue96_0_0, case3PortValue96_0_1, case3PortValue96_0_2, case3PortValue96_0_3, case3PortValue96_0_4, case3PortValue96_0_5, case3PortValue96_0_6, case3PortValue96_0_7]
#print axioms case3PortValues96Part0

theorem case3PortKeys96Part0 : case3R96Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R96Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey96_0_0, case3PortKey96_0_1, case3PortKey96_0_2, case3PortKey96_0_3, case3PortKey96_0_4, case3PortKey96_0_5, case3PortKey96_0_6, case3PortKey96_0_7, True.intro⟩
#print axioms case3PortKeys96Part0

private theorem case3PortValue96_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry151.2) && ((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry152.2) && (sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry158.2))) && ((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry159.2) && ((sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry174.2) && (sparseRow (case3LookupBlock case3BlockCache 96) case3BEntry207.2)))) = true := by decide +kernel

theorem case3PortValue96_1_0 : case3RowOk ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry151 case3PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue96_1_0_batch).1).1))
#print axioms case3PortValue96_1_0

theorem case3PortKey96_1_0 : decide (((96,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey96_1_0

theorem case3PortValue96_1_1 : case3RowOk ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry152 case3PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_1_0_batch).1).2).1))
#print axioms case3PortValue96_1_1

theorem case3PortKey96_1_1 : decide (((96,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey96_1_1

theorem case3PortValue96_1_2 : case3RowOk ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry158 case3PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_1_0_batch).1).2).2))
#print axioms case3PortValue96_1_2

theorem case3PortKey96_1_2 : decide (((96,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey96_1_2

theorem case3PortValue96_1_3 : case3RowOk ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry159 case3PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue96_1_0_batch).2).1))
#print axioms case3PortValue96_1_3

theorem case3PortKey96_1_3 : decide (((96,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey96_1_3

theorem case3PortValue96_1_4 : case3RowOk ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry174 case3PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_1_0_batch).2).2).1))
#print axioms case3PortValue96_1_4

theorem case3PortKey96_1_4 : decide (((96,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey96_1_4

theorem case3PortValue96_1_5 : case3RowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 96 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue96_1_0_batch).2).2).2))
#print axioms case3PortValue96_1_5

theorem case3PortKey96_1_5 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey96_1_5

theorem case3PortValues96Part1 : case3R96Part1.all case3RowOk = true := by
  simp only [case3R96Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue96_1_0, case3PortValue96_1_1, case3PortValue96_1_2, case3PortValue96_1_3, case3PortValue96_1_4, case3PortValue96_1_5]
#print axioms case3PortValues96Part1

theorem case3PortKeys96Part1 : case3R96Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R96Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey96_1_0, case3PortKey96_1_1, case3PortKey96_1_2, case3PortKey96_1_3, case3PortKey96_1_4, case3PortKey96_1_5, True.intro⟩
#print axioms case3PortKeys96Part1

theorem case3PortValues96 : case3R96.all case3RowOk = true := by
  simp only [case3R96, List.all_append, Bool.true_and, case3PortValues96Part0, case3PortValues96Part1]
#print axioms case3PortValues96

theorem case3PortKeys96 : case3R96.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R96, List.all_append, Bool.true_and, case3PortKeys96Part0, case3PortKeys96Part1]
#print axioms case3PortKeys96

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue97_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry141.2))) && (((sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry150.2)) && ((sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 97) case3BEntry208.2)))) = true := by decide +kernel

theorem case3PortValue97_0_0 : case3RowOk ((97,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).1).1).1))
#print axioms case3PortValue97_0_0

theorem case3PortKey97_0_0 : decide (((97,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey97_0_0

theorem case3PortValue97_0_1 : case3RowOk ((97,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).1).1).2))
#print axioms case3PortValue97_0_1

theorem case3PortKey97_0_1 : decide (((97,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey97_0_1

theorem case3PortValue97_0_2 : case3RowOk ((97,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).1).2).1))
#print axioms case3PortValue97_0_2

theorem case3PortKey97_0_2 : decide (((97,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey97_0_2

theorem case3PortValue97_0_3 : case3RowOk ((97,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).1).2).2))
#print axioms case3PortValue97_0_3

theorem case3PortKey97_0_3 : decide (((97,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey97_0_3

theorem case3PortValue97_0_4 : case3RowOk ((97,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).2).1).1))
#print axioms case3PortValue97_0_4

theorem case3PortKey97_0_4 : decide (((97,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey97_0_4

theorem case3PortValue97_0_5 : case3RowOk ((97,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).2).1).2))
#print axioms case3PortValue97_0_5

theorem case3PortKey97_0_5 : decide (((97,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey97_0_5

theorem case3PortValue97_0_6 : case3RowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).2).2).1))
#print axioms case3PortValue97_0_6

theorem case3PortKey97_0_6 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey97_0_6

theorem case3PortValue97_0_7 : case3RowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 97 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue97_0_0_batch).2).2).2))
#print axioms case3PortValue97_0_7

theorem case3PortKey97_0_7 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey97_0_7

theorem case3PortValues97Part0 : case3R97Part0.all case3RowOk = true := by
  simp only [case3R97Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue97_0_0, case3PortValue97_0_1, case3PortValue97_0_2, case3PortValue97_0_3, case3PortValue97_0_4, case3PortValue97_0_5, case3PortValue97_0_6, case3PortValue97_0_7]
#print axioms case3PortValues97Part0

theorem case3PortKeys97Part0 : case3R97Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R97Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey97_0_0, case3PortKey97_0_1, case3PortKey97_0_2, case3PortKey97_0_3, case3PortKey97_0_4, case3PortKey97_0_5, case3PortKey97_0_6, case3PortKey97_0_7, True.intro⟩
#print axioms case3PortKeys97Part0

theorem case3PortValues97 : case3R97.all case3RowOk = true := case3PortValues97Part0
#print axioms case3PortValues97

theorem case3PortKeys97 : case3R97.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys97Part0
#print axioms case3PortKeys97

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue98_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 98) case3BEntry138.2) && ((sparseRow (case3LookupBlock case3BlockCache 98) case3BEntry139.2) && (sparseRow (case3LookupBlock case3BlockCache 98) case3BEntry207.2))) && ((sparseRow (case3LookupBlock case3BlockCache 98) case3BEntry208.2) && ((sparseRow (case3LookupBlock case3BlockCache 98) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 98) case3BEntry213.2)))) = true := by decide +kernel

theorem case3PortValue98_0_0 : case3RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 98 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue98_0_0_batch).1).1))
#print axioms case3PortValue98_0_0

theorem case3PortKey98_0_0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey98_0_0

theorem case3PortValue98_0_1 : case3RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 98 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue98_0_0_batch).1).2).1))
#print axioms case3PortValue98_0_1

theorem case3PortKey98_0_1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey98_0_1

theorem case3PortValue98_0_2 : case3RowOk ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 98 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue98_0_0_batch).1).2).2))
#print axioms case3PortValue98_0_2

theorem case3PortKey98_0_2 : decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey98_0_2

theorem case3PortValue98_0_3 : case3RowOk ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 98 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue98_0_0_batch).2).1))
#print axioms case3PortValue98_0_3

theorem case3PortKey98_0_3 : decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey98_0_3

theorem case3PortValue98_0_4 : case3RowOk ((98,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 98 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue98_0_0_batch).2).2).1))
#print axioms case3PortValue98_0_4

theorem case3PortKey98_0_4 : decide (((98,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey98_0_4

theorem case3PortValue98_0_5 : case3RowOk ((98,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 98 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue98_0_0_batch).2).2).2))
#print axioms case3PortValue98_0_5

theorem case3PortKey98_0_5 : decide (((98,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey98_0_5

theorem case3PortValues98Part0 : case3R98Part0.all case3RowOk = true := by
  simp only [case3R98Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue98_0_0, case3PortValue98_0_1, case3PortValue98_0_2, case3PortValue98_0_3, case3PortValue98_0_4, case3PortValue98_0_5]
#print axioms case3PortValues98Part0

theorem case3PortKeys98Part0 : case3R98Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R98Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey98_0_0, case3PortKey98_0_1, case3PortKey98_0_2, case3PortKey98_0_3, case3PortKey98_0_4, case3PortKey98_0_5, True.intro⟩
#print axioms case3PortKeys98Part0

theorem case3PortValues98 : case3R98.all case3RowOk = true := case3PortValues98Part0
#print axioms case3PortValues98

theorem case3PortKeys98 : case3R98.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys98Part0
#print axioms case3PortKeys98

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue99_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 99) case3BEntry207.2) && ((sparseRow (case3LookupBlock case3BlockCache 99) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 99) case3BEntry209.2))) && ((sparseRow (case3LookupBlock case3BlockCache 99) case3BEntry210.2) && ((sparseRow (case3LookupBlock case3BlockCache 99) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 99) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue99_0_0 : case3RowOk ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 99 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue99_0_0_batch).1).1))
#print axioms case3PortValue99_0_0

theorem case3PortKey99_0_0 : decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey99_0_0

theorem case3PortValue99_0_1 : case3RowOk ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 99 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue99_0_0_batch).1).2).1))
#print axioms case3PortValue99_0_1

theorem case3PortKey99_0_1 : decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey99_0_1

theorem case3PortValue99_0_2 : case3RowOk ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 99 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue99_0_0_batch).1).2).2))
#print axioms case3PortValue99_0_2

theorem case3PortKey99_0_2 : decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey99_0_2

theorem case3PortValue99_0_3 : case3RowOk ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 99 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue99_0_0_batch).2).1))
#print axioms case3PortValue99_0_3

theorem case3PortKey99_0_3 : decide (((99,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey99_0_3

theorem case3PortValue99_0_4 : case3RowOk ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 99 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue99_0_0_batch).2).2).1))
#print axioms case3PortValue99_0_4

theorem case3PortKey99_0_4 : decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey99_0_4

theorem case3PortValue99_0_5 : case3RowOk ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 99 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue99_0_0_batch).2).2).2))
#print axioms case3PortValue99_0_5

theorem case3PortKey99_0_5 : decide (((99,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey99_0_5

theorem case3PortValues99Part0 : case3R99Part0.all case3RowOk = true := by
  simp only [case3R99Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue99_0_0, case3PortValue99_0_1, case3PortValue99_0_2, case3PortValue99_0_3, case3PortValue99_0_4, case3PortValue99_0_5]
#print axioms case3PortValues99Part0

theorem case3PortKeys99Part0 : case3R99Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R99Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey99_0_0, case3PortKey99_0_1, case3PortKey99_0_2, case3PortKey99_0_3, case3PortKey99_0_4, case3PortKey99_0_5, True.intro⟩
#print axioms case3PortKeys99Part0

theorem case3PortValues99 : case3R99.all case3RowOk = true := case3PortValues99Part0
#print axioms case3PortValues99

theorem case3PortKeys99 : case3R99.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys99Part0
#print axioms case3PortKeys99

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue100_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry213.2)) && ((sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry214.2) && (sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry215.2)))) = true := by decide +kernel

theorem case3PortValue100_0_0 : case3RowOk ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).1).1).1))
#print axioms case3PortValue100_0_0

theorem case3PortKey100_0_0 : decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey100_0_0

theorem case3PortValue100_0_1 : case3RowOk ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).1).1).2))
#print axioms case3PortValue100_0_1

theorem case3PortKey100_0_1 : decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey100_0_1

theorem case3PortValue100_0_2 : case3RowOk ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).1).2).1))
#print axioms case3PortValue100_0_2

theorem case3PortKey100_0_2 : decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey100_0_2

theorem case3PortValue100_0_3 : case3RowOk ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).1).2).2))
#print axioms case3PortValue100_0_3

theorem case3PortKey100_0_3 : decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey100_0_3

theorem case3PortValue100_0_4 : case3RowOk ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).2).1).1))
#print axioms case3PortValue100_0_4

theorem case3PortKey100_0_4 : decide (((100,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey100_0_4

theorem case3PortValue100_0_5 : case3RowOk ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).2).1).2))
#print axioms case3PortValue100_0_5

theorem case3PortKey100_0_5 : decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey100_0_5

theorem case3PortValue100_0_6 : case3RowOk ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).2).2).1))
#print axioms case3PortValue100_0_6

theorem case3PortKey100_0_6 : decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey100_0_6

theorem case3PortValue100_0_7 : case3RowOk ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue100_0_0_batch).2).2).2))
#print axioms case3PortValue100_0_7

theorem case3PortKey100_0_7 : decide (((100,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey100_0_7

theorem case3PortValues100Part0 : case3R100Part0.all case3RowOk = true := by
  simp only [case3R100Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue100_0_0, case3PortValue100_0_1, case3PortValue100_0_2, case3PortValue100_0_3, case3PortValue100_0_4, case3PortValue100_0_5, case3PortValue100_0_6, case3PortValue100_0_7]
#print axioms case3PortValues100Part0

theorem case3PortKeys100Part0 : case3R100Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R100Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey100_0_0, case3PortKey100_0_1, case3PortKey100_0_2, case3PortKey100_0_3, case3PortKey100_0_4, case3PortKey100_0_5, case3PortKey100_0_6, case3PortKey100_0_7, True.intro⟩
#print axioms case3PortKeys100Part0

private theorem case3PortValue100_1_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 100) case3BEntry217.2) = true := by decide +kernel

theorem case3PortValue100_1_0 : case3RowOk ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 100 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero case3PortValue100_1_0_batch))
#print axioms case3PortValue100_1_0

theorem case3PortKey100_1_0 : decide (((100,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey100_1_0

theorem case3PortValues100Part1 : case3R100Part1.all case3RowOk = true := by
  simp only [case3R100Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue100_1_0]
#print axioms case3PortValues100Part1

theorem case3PortKeys100Part1 : case3R100Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R100Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey100_1_0, True.intro⟩
#print axioms case3PortKeys100Part1

theorem case3PortValues100 : case3R100.all case3RowOk = true := by
  simp only [case3R100, List.all_append, Bool.true_and, case3PortValues100Part0, case3PortValues100Part1]
#print axioms case3PortValues100

theorem case3PortKeys100 : case3R100.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R100, List.all_append, Bool.true_and, case3PortKeys100Part0, case3PortKeys100Part1]
#print axioms case3PortKeys100

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue101_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry210.2))) && (((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry211.2) && (sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry212.2)) && ((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue101_0_0 : case3RowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).1).1).1))
#print axioms case3PortValue101_0_0

theorem case3PortKey101_0_0 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey101_0_0

theorem case3PortValue101_0_1 : case3RowOk ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).1).1).2))
#print axioms case3PortValue101_0_1

theorem case3PortKey101_0_1 : decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey101_0_1

theorem case3PortValue101_0_2 : case3RowOk ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).1).2).1))
#print axioms case3PortValue101_0_2

theorem case3PortKey101_0_2 : decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey101_0_2

theorem case3PortValue101_0_3 : case3RowOk ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).1).2).2))
#print axioms case3PortValue101_0_3

theorem case3PortKey101_0_3 : decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey101_0_3

theorem case3PortValue101_0_4 : case3RowOk ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry211 case3PortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).2).1).1))
#print axioms case3PortValue101_0_4

theorem case3PortKey101_0_4 : decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey101_0_4

theorem case3PortValue101_0_5 : case3RowOk ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry212 case3PortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).2).1).2))
#print axioms case3PortValue101_0_5

theorem case3PortKey101_0_5 : decide (((101,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey101_0_5

theorem case3PortValue101_0_6 : case3RowOk ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).2).2).1))
#print axioms case3PortValue101_0_6

theorem case3PortKey101_0_6 : decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey101_0_6

theorem case3PortValue101_0_7 : case3RowOk ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_0_0_batch).2).2).2))
#print axioms case3PortValue101_0_7

theorem case3PortKey101_0_7 : decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey101_0_7

theorem case3PortValues101Part0 : case3R101Part0.all case3RowOk = true := by
  simp only [case3R101Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue101_0_0, case3PortValue101_0_1, case3PortValue101_0_2, case3PortValue101_0_3, case3PortValue101_0_4, case3PortValue101_0_5, case3PortValue101_0_6, case3PortValue101_0_7]
#print axioms case3PortValues101Part0

theorem case3PortKeys101Part0 : case3R101Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R101Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey101_0_0, case3PortKey101_0_1, case3PortKey101_0_2, case3PortKey101_0_3, case3PortKey101_0_4, case3PortKey101_0_5, case3PortKey101_0_6, case3PortKey101_0_7, True.intro⟩
#print axioms case3PortKeys101Part0

private theorem case3PortValue101_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry215.2) && (sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry216.2)) && ((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry217.2) && ((sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry218.2) && (sparseRow (case3LookupBlock case3BlockCache 101) case3BEntry238.2)))) = true := by decide +kernel

theorem case3PortValue101_1_0 : case3RowOk ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry215 case3PortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue101_1_0_batch).1).1))
#print axioms case3PortValue101_1_0

theorem case3PortKey101_1_0 : decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey101_1_0

theorem case3PortValue101_1_1 : case3RowOk ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry216 case3PortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue101_1_0_batch).1).2))
#print axioms case3PortValue101_1_1

theorem case3PortKey101_1_1 : decide (((101,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey101_1_1

theorem case3PortValue101_1_2 : case3RowOk ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry217 case3PortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue101_1_0_batch).2).1))
#print axioms case3PortValue101_1_2

theorem case3PortKey101_1_2 : decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey101_1_2

theorem case3PortValue101_1_3 : case3RowOk ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry218 case3PortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_1_0_batch).2).2).1))
#print axioms case3PortValue101_1_3

theorem case3PortKey101_1_3 : decide (((101,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey101_1_3

theorem case3PortValue101_1_4 : case3RowOk ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 101 case3BEntry238 case3PortBLookup238 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue101_1_0_batch).2).2).2))
#print axioms case3PortValue101_1_4

theorem case3PortKey101_1_4 : decide (((101,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey101_1_4

theorem case3PortValues101Part1 : case3R101Part1.all case3RowOk = true := by
  simp only [case3R101Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue101_1_0, case3PortValue101_1_1, case3PortValue101_1_2, case3PortValue101_1_3, case3PortValue101_1_4]
#print axioms case3PortValues101Part1

theorem case3PortKeys101Part1 : case3R101Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R101Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey101_1_0, case3PortKey101_1_1, case3PortKey101_1_2, case3PortKey101_1_3, case3PortKey101_1_4, True.intro⟩
#print axioms case3PortKeys101Part1

theorem case3PortValues101 : case3R101.all case3RowOk = true := by
  simp only [case3R101, List.all_append, Bool.true_and, case3PortValues101Part0, case3PortValues101Part1]
#print axioms case3PortValues101

theorem case3PortKeys101 : case3R101.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R101, List.all_append, Bool.true_and, case3PortKeys101Part0, case3PortKeys101Part1]
#print axioms case3PortKeys101

end Conjectures.Erdos.P931.FourThree
