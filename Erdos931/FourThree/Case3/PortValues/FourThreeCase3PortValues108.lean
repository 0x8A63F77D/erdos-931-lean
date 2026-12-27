module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue108_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 108) case3BEntry138.2) && ((sparseRow (case3LookupBlock case3BlockCache 108) case3BEntry139.2) && (sparseRow (case3LookupBlock case3BlockCache 108) case3BEntry140.2))) && ((sparseRow (case3LookupBlock case3BlockCache 108) case3BEntry141.2) && ((sparseRow (case3LookupBlock case3BlockCache 108) case3BEntry149.2) && (sparseRow (case3LookupBlock case3BlockCache 108) case3BEntry150.2)))) = true := by decide +kernel

theorem case3PortValue108_0_0 : case3RowOk ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 108 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue108_0_0_batch).1).1))
#print axioms case3PortValue108_0_0

theorem case3PortKey108_0_0 : decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey108_0_0

theorem case3PortValue108_0_1 : case3RowOk ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 108 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue108_0_0_batch).1).2).1))
#print axioms case3PortValue108_0_1

theorem case3PortKey108_0_1 : decide (((108,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey108_0_1

theorem case3PortValue108_0_2 : case3RowOk ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 108 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue108_0_0_batch).1).2).2))
#print axioms case3PortValue108_0_2

theorem case3PortKey108_0_2 : decide (((108,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey108_0_2

theorem case3PortValue108_0_3 : case3RowOk ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 108 case3BEntry141 case3PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue108_0_0_batch).2).1))
#print axioms case3PortValue108_0_3

theorem case3PortKey108_0_3 : decide (((108,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey108_0_3

theorem case3PortValue108_0_4 : case3RowOk ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 108 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue108_0_0_batch).2).2).1))
#print axioms case3PortValue108_0_4

theorem case3PortKey108_0_4 : decide (((108,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey108_0_4

theorem case3PortValue108_0_5 : case3RowOk ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 108 case3BEntry150 case3PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue108_0_0_batch).2).2).2))
#print axioms case3PortValue108_0_5

theorem case3PortKey108_0_5 : decide (((108,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey108_0_5

theorem case3PortValues108Part0 : case3R108Part0.all case3RowOk = true := by
  simp only [case3R108Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue108_0_0, case3PortValue108_0_1, case3PortValue108_0_2, case3PortValue108_0_3, case3PortValue108_0_4, case3PortValue108_0_5]
#print axioms case3PortValues108Part0

theorem case3PortKeys108Part0 : case3R108Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R108Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey108_0_0, case3PortKey108_0_1, case3PortKey108_0_2, case3PortKey108_0_3, case3PortKey108_0_4, case3PortKey108_0_5, True.intro⟩
#print axioms case3PortKeys108Part0

theorem case3PortValues108 : case3R108.all case3RowOk = true := case3PortValues108Part0
#print axioms case3PortValues108

theorem case3PortKeys108 : case3R108.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys108Part0
#print axioms case3PortKeys108

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue109_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 109) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 109) case3BEntry139.2)) = true := by decide +kernel

theorem case3PortValue109_0_0 : case3RowOk ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 109 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue109_0_0_batch).1))
#print axioms case3PortValue109_0_0

theorem case3PortKey109_0_0 : decide (((109,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey109_0_0

theorem case3PortValue109_0_1 : case3RowOk ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 109 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue109_0_0_batch).2))
#print axioms case3PortValue109_0_1

theorem case3PortKey109_0_1 : decide (((109,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey109_0_1

theorem case3PortValues109Part0 : case3R109Part0.all case3RowOk = true := by
  simp only [case3R109Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue109_0_0, case3PortValue109_0_1]
#print axioms case3PortValues109Part0

theorem case3PortKeys109Part0 : case3R109Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R109Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey109_0_0, case3PortKey109_0_1, True.intro⟩
#print axioms case3PortKeys109Part0

theorem case3PortValues109 : case3R109.all case3RowOk = true := case3PortValues109Part0
#print axioms case3PortValues109

theorem case3PortKeys109 : case3R109.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys109Part0
#print axioms case3PortKeys109

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue110_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 110) case3BEntry207.2) = true := by decide +kernel

theorem case3PortValue110_0_0 : case3RowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 110 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero case3PortValue110_0_0_batch))
#print axioms case3PortValue110_0_0

theorem case3PortKey110_0_0 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey110_0_0

theorem case3PortValues110Part0 : case3R110Part0.all case3RowOk = true := by
  simp only [case3R110Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue110_0_0]
#print axioms case3PortValues110Part0

theorem case3PortKeys110Part0 : case3R110Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R110Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey110_0_0, True.intro⟩
#print axioms case3PortKeys110Part0

theorem case3PortValues110 : case3R110.all case3RowOk = true := case3PortValues110Part0
#print axioms case3PortValues110

theorem case3PortKeys110 : case3R110.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys110Part0
#print axioms case3PortKeys110

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue111_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 111) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 111) case3BEntry208.2)) = true := by decide +kernel

theorem case3PortValue111_0_0 : case3RowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 111 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue111_0_0_batch).1))
#print axioms case3PortValue111_0_0

theorem case3PortKey111_0_0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey111_0_0

theorem case3PortValue111_0_1 : case3RowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 111 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue111_0_0_batch).2))
#print axioms case3PortValue111_0_1

theorem case3PortKey111_0_1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey111_0_1

theorem case3PortValues111Part0 : case3R111Part0.all case3RowOk = true := by
  simp only [case3R111Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue111_0_0, case3PortValue111_0_1]
#print axioms case3PortValues111Part0

theorem case3PortKeys111Part0 : case3R111Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R111Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey111_0_0, case3PortKey111_0_1, True.intro⟩
#print axioms case3PortKeys111Part0

theorem case3PortValues111 : case3R111.all case3RowOk = true := case3PortValues111Part0
#print axioms case3PortValues111

theorem case3PortKeys111 : case3R111.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys111Part0
#print axioms case3PortKeys111

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue112_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 112) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 112) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 112) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 112) case3BEntry213.2))) = true := by decide +kernel

theorem case3PortValue112_0_0 : case3RowOk ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 112 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue112_0_0_batch).1).1))
#print axioms case3PortValue112_0_0

theorem case3PortKey112_0_0 : decide (((112,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey112_0_0

theorem case3PortValue112_0_1 : case3RowOk ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 112 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue112_0_0_batch).1).2))
#print axioms case3PortValue112_0_1

theorem case3PortKey112_0_1 : decide (((112,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey112_0_1

theorem case3PortValue112_0_2 : case3RowOk ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 112 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue112_0_0_batch).2).1))
#print axioms case3PortValue112_0_2

theorem case3PortKey112_0_2 : decide (((112,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey112_0_2

theorem case3PortValue112_0_3 : case3RowOk ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 112 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue112_0_0_batch).2).2))
#print axioms case3PortValue112_0_3

theorem case3PortKey112_0_3 : decide (((112,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey112_0_3

theorem case3PortValues112Part0 : case3R112Part0.all case3RowOk = true := by
  simp only [case3R112Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue112_0_0, case3PortValue112_0_1, case3PortValue112_0_2, case3PortValue112_0_3]
#print axioms case3PortValues112Part0

theorem case3PortKeys112Part0 : case3R112Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R112Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey112_0_0, case3PortKey112_0_1, case3PortKey112_0_2, case3PortKey112_0_3, True.intro⟩
#print axioms case3PortKeys112Part0

theorem case3PortValues112 : case3R112.all case3RowOk = true := case3PortValues112Part0
#print axioms case3PortValues112

theorem case3PortKeys112 : case3R112.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys112Part0
#print axioms case3PortKeys112

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue113_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 113) case3BEntry207.2) && ((sparseRow (case3LookupBlock case3BlockCache 113) case3BEntry208.2) && (sparseRow (case3LookupBlock case3BlockCache 113) case3BEntry209.2))) && ((sparseRow (case3LookupBlock case3BlockCache 113) case3BEntry210.2) && ((sparseRow (case3LookupBlock case3BlockCache 113) case3BEntry213.2) && (sparseRow (case3LookupBlock case3BlockCache 113) case3BEntry214.2)))) = true := by decide +kernel

theorem case3PortValue113_0_0 : case3RowOk ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 113 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue113_0_0_batch).1).1))
#print axioms case3PortValue113_0_0

theorem case3PortKey113_0_0 : decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey113_0_0

theorem case3PortValue113_0_1 : case3RowOk ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 113 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue113_0_0_batch).1).2).1))
#print axioms case3PortValue113_0_1

theorem case3PortKey113_0_1 : decide (((113,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey113_0_1

theorem case3PortValue113_0_2 : case3RowOk ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 113 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue113_0_0_batch).1).2).2))
#print axioms case3PortValue113_0_2

theorem case3PortKey113_0_2 : decide (((113,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey113_0_2

theorem case3PortValue113_0_3 : case3RowOk ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 113 case3BEntry210 case3PortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue113_0_0_batch).2).1))
#print axioms case3PortValue113_0_3

theorem case3PortKey113_0_3 : decide (((113,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey113_0_3

theorem case3PortValue113_0_4 : case3RowOk ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 113 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue113_0_0_batch).2).2).1))
#print axioms case3PortValue113_0_4

theorem case3PortKey113_0_4 : decide (((113,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey113_0_4

theorem case3PortValue113_0_5 : case3RowOk ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 113 case3BEntry214 case3PortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue113_0_0_batch).2).2).2))
#print axioms case3PortValue113_0_5

theorem case3PortKey113_0_5 : decide (((113,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey113_0_5

theorem case3PortValues113Part0 : case3R113Part0.all case3RowOk = true := by
  simp only [case3R113Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue113_0_0, case3PortValue113_0_1, case3PortValue113_0_2, case3PortValue113_0_3, case3PortValue113_0_4, case3PortValue113_0_5]
#print axioms case3PortValues113Part0

theorem case3PortKeys113Part0 : case3R113Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R113Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey113_0_0, case3PortKey113_0_1, case3PortKey113_0_2, case3PortKey113_0_3, case3PortKey113_0_4, case3PortKey113_0_5, True.intro⟩
#print axioms case3PortKeys113Part0

theorem case3PortValues113 : case3R113.all case3RowOk = true := case3PortValues113Part0
#print axioms case3PortValues113

theorem case3PortKeys113 : case3R113.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys113Part0
#print axioms case3PortKeys113

end Conjectures.Erdos.P931.FourThree
