module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue48_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 48) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 48) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 48) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 48) case3BEntry11.2))) = true := by decide +kernel

theorem case3PortValue48_0_0 : case3RowOk ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 48 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue48_0_0_batch).1).1))
#print axioms case3PortValue48_0_0

theorem case3PortKey48_0_0 : decide (((48,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey48_0_0

theorem case3PortValue48_0_1 : case3RowOk ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 48 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue48_0_0_batch).1).2))
#print axioms case3PortValue48_0_1

theorem case3PortKey48_0_1 : decide (((48,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey48_0_1

theorem case3PortValue48_0_2 : case3RowOk ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 48 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue48_0_0_batch).2).1))
#print axioms case3PortValue48_0_2

theorem case3PortKey48_0_2 : decide (((48,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey48_0_2

theorem case3PortValue48_0_3 : case3RowOk ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 48 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue48_0_0_batch).2).2))
#print axioms case3PortValue48_0_3

theorem case3PortKey48_0_3 : decide (((48,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey48_0_3

theorem case3PortValues48Part0 : case3R48Part0.all case3RowOk = true := by
  simp only [case3R48Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue48_0_0, case3PortValue48_0_1, case3PortValue48_0_2, case3PortValue48_0_3]
#print axioms case3PortValues48Part0

theorem case3PortKeys48Part0 : case3R48Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R48Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey48_0_0, case3PortKey48_0_1, case3PortKey48_0_2, case3PortKey48_0_3, True.intro⟩
#print axioms case3PortKeys48Part0

theorem case3PortValues48 : case3R48.all case3RowOk = true := case3PortValues48Part0
#print axioms case3PortValues48

theorem case3PortKeys48 : case3R48.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys48Part0
#print axioms case3PortKeys48

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue49_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 49) case3BEntry0.2) = true := by decide +kernel

theorem case3PortValue49_0_0 : case3RowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 49 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero case3PortValue49_0_0_batch))
#print axioms case3PortValue49_0_0

theorem case3PortKey49_0_0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey49_0_0

theorem case3PortValues49Part0 : case3R49Part0.all case3RowOk = true := by
  simp only [case3R49Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue49_0_0]
#print axioms case3PortValues49Part0

theorem case3PortKeys49Part0 : case3R49Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R49Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey49_0_0, True.intro⟩
#print axioms case3PortKeys49Part0

theorem case3PortValues49 : case3R49.all case3RowOk = true := case3PortValues49Part0
#print axioms case3PortValues49

theorem case3PortKeys49 : case3R49.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys49Part0
#print axioms case3PortKeys49

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues50 : case3R50.all case3RowOk = true := rfl
#print axioms case3PortValues50

theorem case3PortKeys50 : case3R50.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys50

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue51_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 51) case3BEntry69.2) = true := by decide +kernel

theorem case3PortValue51_0_0 : case3RowOk ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 51 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero case3PortValue51_0_0_batch))
#print axioms case3PortValue51_0_0

theorem case3PortKey51_0_0 : decide (((51,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey51_0_0

theorem case3PortValues51Part0 : case3R51Part0.all case3RowOk = true := by
  simp only [case3R51Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue51_0_0]
#print axioms case3PortValues51Part0

theorem case3PortKeys51Part0 : case3R51Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R51Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey51_0_0, True.intro⟩
#print axioms case3PortKeys51Part0

theorem case3PortValues51 : case3R51.all case3RowOk = true := case3PortValues51Part0
#print axioms case3PortValues51

theorem case3PortKeys51 : case3R51.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys51Part0
#print axioms case3PortKeys51

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue52_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 52) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 52) case3BEntry70.2)) = true := by decide +kernel

theorem case3PortValue52_0_0 : case3RowOk ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 52 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue52_0_0_batch).1))
#print axioms case3PortValue52_0_0

theorem case3PortKey52_0_0 : decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey52_0_0

theorem case3PortValue52_0_1 : case3RowOk ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 52 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue52_0_0_batch).2))
#print axioms case3PortValue52_0_1

theorem case3PortKey52_0_1 : decide (((52,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey52_0_1

theorem case3PortValues52Part0 : case3R52Part0.all case3RowOk = true := by
  simp only [case3R52Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue52_0_0, case3PortValue52_0_1]
#print axioms case3PortValues52Part0

theorem case3PortKeys52Part0 : case3R52Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R52Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey52_0_0, case3PortKey52_0_1, True.intro⟩
#print axioms case3PortKeys52Part0

theorem case3PortValues52 : case3R52.all case3RowOk = true := case3PortValues52Part0
#print axioms case3PortValues52

theorem case3PortKeys52 : case3R52.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys52Part0
#print axioms case3PortKeys52

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue53_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 53) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 53) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 53) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 53) case3BEntry75.2))) = true := by decide +kernel

theorem case3PortValue53_0_0 : case3RowOk ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 53 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue53_0_0_batch).1).1))
#print axioms case3PortValue53_0_0

theorem case3PortKey53_0_0 : decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey53_0_0

theorem case3PortValue53_0_1 : case3RowOk ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 53 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue53_0_0_batch).1).2))
#print axioms case3PortValue53_0_1

theorem case3PortKey53_0_1 : decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey53_0_1

theorem case3PortValue53_0_2 : case3RowOk ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 53 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue53_0_0_batch).2).1))
#print axioms case3PortValue53_0_2

theorem case3PortKey53_0_2 : decide (((53,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey53_0_2

theorem case3PortValue53_0_3 : case3RowOk ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 53 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue53_0_0_batch).2).2))
#print axioms case3PortValue53_0_3

theorem case3PortKey53_0_3 : decide (((53,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey53_0_3

theorem case3PortValues53Part0 : case3R53Part0.all case3RowOk = true := by
  simp only [case3R53Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue53_0_0, case3PortValue53_0_1, case3PortValue53_0_2, case3PortValue53_0_3]
#print axioms case3PortValues53Part0

theorem case3PortKeys53Part0 : case3R53Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R53Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey53_0_0, case3PortKey53_0_1, case3PortKey53_0_2, case3PortKey53_0_3, True.intro⟩
#print axioms case3PortKeys53Part0

theorem case3PortValues53 : case3R53.all case3RowOk = true := case3PortValues53Part0
#print axioms case3PortValues53

theorem case3PortKeys53 : case3R53.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys53Part0
#print axioms case3PortKeys53

end Conjectures.Erdos.P931.FourThree
