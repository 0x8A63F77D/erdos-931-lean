module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue30_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry12.2)))) = true := by decide +kernel

theorem case3PortValue30_0_0 : case3RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).1).1).1))
#print axioms case3PortValue30_0_0

theorem case3PortKey30_0_0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey30_0_0

theorem case3PortValue30_0_1 : case3RowOk ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).1).1).2))
#print axioms case3PortValue30_0_1

theorem case3PortKey30_0_1 : decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey30_0_1

theorem case3PortValue30_0_2 : case3RowOk ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).1).2).1))
#print axioms case3PortValue30_0_2

theorem case3PortKey30_0_2 : decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey30_0_2

theorem case3PortValue30_0_3 : case3RowOk ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).1).2).2))
#print axioms case3PortValue30_0_3

theorem case3PortKey30_0_3 : decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey30_0_3

theorem case3PortValue30_0_4 : case3RowOk ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).2).1).1))
#print axioms case3PortValue30_0_4

theorem case3PortKey30_0_4 : decide (((30,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey30_0_4

theorem case3PortValue30_0_5 : case3RowOk ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).2).1).2))
#print axioms case3PortValue30_0_5

theorem case3PortKey30_0_5 : decide (((30,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey30_0_5

theorem case3PortValue30_0_6 : case3RowOk ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).2).2).1))
#print axioms case3PortValue30_0_6

theorem case3PortKey30_0_6 : decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey30_0_6

theorem case3PortValue30_0_7 : case3RowOk ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_0_0_batch).2).2).2))
#print axioms case3PortValue30_0_7

theorem case3PortKey30_0_7 : decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey30_0_7

theorem case3PortValues30Part0 : case3R30Part0.all case3RowOk = true := by
  simp only [case3R30Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue30_0_0, case3PortValue30_0_1, case3PortValue30_0_2, case3PortValue30_0_3, case3PortValue30_0_4, case3PortValue30_0_5, case3PortValue30_0_6, case3PortValue30_0_7]
#print axioms case3PortValues30Part0

theorem case3PortKeys30Part0 : case3R30Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R30Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey30_0_0, case3PortKey30_0_1, case3PortKey30_0_2, case3PortKey30_0_3, case3PortKey30_0_4, case3PortKey30_0_5, case3PortKey30_0_6, case3PortKey30_0_7, True.intro⟩
#print axioms case3PortKeys30Part0

private theorem case3PortValue30_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry13.2) && ((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry20.2))) && ((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry21.2) && ((sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry36.2) && (sparseRow (case3LookupBlock case3BlockCache 30) case3BEntry69.2)))) = true := by decide +kernel

theorem case3PortValue30_1_0 : case3RowOk ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue30_1_0_batch).1).1))
#print axioms case3PortValue30_1_0

theorem case3PortKey30_1_0 : decide (((30,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey30_1_0

theorem case3PortValue30_1_1 : case3RowOk ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_1_0_batch).1).2).1))
#print axioms case3PortValue30_1_1

theorem case3PortKey30_1_1 : decide (((30,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey30_1_1

theorem case3PortValue30_1_2 : case3RowOk ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_1_0_batch).1).2).2))
#print axioms case3PortValue30_1_2

theorem case3PortKey30_1_2 : decide (((30,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey30_1_2

theorem case3PortValue30_1_3 : case3RowOk ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue30_1_0_batch).2).1))
#print axioms case3PortValue30_1_3

theorem case3PortKey30_1_3 : decide (((30,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey30_1_3

theorem case3PortValue30_1_4 : case3RowOk ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry36 case3PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_1_0_batch).2).2).1))
#print axioms case3PortValue30_1_4

theorem case3PortKey30_1_4 : decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey30_1_4

theorem case3PortValue30_1_5 : case3RowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 30 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue30_1_0_batch).2).2).2))
#print axioms case3PortValue30_1_5

theorem case3PortKey30_1_5 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey30_1_5

theorem case3PortValues30Part1 : case3R30Part1.all case3RowOk = true := by
  simp only [case3R30Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue30_1_0, case3PortValue30_1_1, case3PortValue30_1_2, case3PortValue30_1_3, case3PortValue30_1_4, case3PortValue30_1_5]
#print axioms case3PortValues30Part1

theorem case3PortKeys30Part1 : case3R30Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R30Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey30_1_0, case3PortKey30_1_1, case3PortKey30_1_2, case3PortKey30_1_3, case3PortKey30_1_4, case3PortKey30_1_5, True.intro⟩
#print axioms case3PortKeys30Part1

theorem case3PortValues30 : case3R30.all case3RowOk = true := by
  simp only [case3R30, List.all_append, Bool.true_and, case3PortValues30Part0, case3PortValues30Part1]
#print axioms case3PortValues30

theorem case3PortKeys30 : case3R30.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R30, List.all_append, Bool.true_and, case3PortKeys30Part0, case3PortKeys30Part1]
#print axioms case3PortKeys30

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue31_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry12.2)) && ((sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 31) case3BEntry70.2)))) = true := by decide +kernel

theorem case3PortValue31_0_0 : case3RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).1).1).1))
#print axioms case3PortValue31_0_0

theorem case3PortKey31_0_0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey31_0_0

theorem case3PortValue31_0_1 : case3RowOk ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).1).1).2))
#print axioms case3PortValue31_0_1

theorem case3PortKey31_0_1 : decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey31_0_1

theorem case3PortValue31_0_2 : case3RowOk ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).1).2).1))
#print axioms case3PortValue31_0_2

theorem case3PortKey31_0_2 : decide (((31,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey31_0_2

theorem case3PortValue31_0_3 : case3RowOk ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).1).2).2))
#print axioms case3PortValue31_0_3

theorem case3PortKey31_0_3 : decide (((31,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey31_0_3

theorem case3PortValue31_0_4 : case3RowOk ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).2).1).1))
#print axioms case3PortValue31_0_4

theorem case3PortKey31_0_4 : decide (((31,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey31_0_4

theorem case3PortValue31_0_5 : case3RowOk ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).2).1).2))
#print axioms case3PortValue31_0_5

theorem case3PortKey31_0_5 : decide (((31,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey31_0_5

theorem case3PortValue31_0_6 : case3RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).2).2).1))
#print axioms case3PortValue31_0_6

theorem case3PortKey31_0_6 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey31_0_6

theorem case3PortValue31_0_7 : case3RowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 31 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue31_0_0_batch).2).2).2))
#print axioms case3PortValue31_0_7

theorem case3PortKey31_0_7 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey31_0_7

theorem case3PortValues31Part0 : case3R31Part0.all case3RowOk = true := by
  simp only [case3R31Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue31_0_0, case3PortValue31_0_1, case3PortValue31_0_2, case3PortValue31_0_3, case3PortValue31_0_4, case3PortValue31_0_5, case3PortValue31_0_6, case3PortValue31_0_7]
#print axioms case3PortValues31Part0

theorem case3PortKeys31Part0 : case3R31Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R31Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey31_0_0, case3PortKey31_0_1, case3PortKey31_0_2, case3PortKey31_0_3, case3PortKey31_0_4, case3PortKey31_0_5, case3PortKey31_0_6, case3PortKey31_0_7, True.intro⟩
#print axioms case3PortKeys31Part0

theorem case3PortValues31 : case3R31.all case3RowOk = true := case3PortValues31Part0
#print axioms case3PortValues31

theorem case3PortKeys31 : case3R31.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys31Part0
#print axioms case3PortKeys31

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue32_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 32) case3BEntry0.2) && ((sparseRow (case3LookupBlock case3BlockCache 32) case3BEntry1.2) && (sparseRow (case3LookupBlock case3BlockCache 32) case3BEntry69.2))) && ((sparseRow (case3LookupBlock case3BlockCache 32) case3BEntry70.2) && ((sparseRow (case3LookupBlock case3BlockCache 32) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 32) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue32_0_0 : case3RowOk ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 32 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue32_0_0_batch).1).1))
#print axioms case3PortValue32_0_0

theorem case3PortKey32_0_0 : decide (((32,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey32_0_0

theorem case3PortValue32_0_1 : case3RowOk ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 32 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue32_0_0_batch).1).2).1))
#print axioms case3PortValue32_0_1

theorem case3PortKey32_0_1 : decide (((32,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey32_0_1

theorem case3PortValue32_0_2 : case3RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 32 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue32_0_0_batch).1).2).2))
#print axioms case3PortValue32_0_2

theorem case3PortKey32_0_2 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey32_0_2

theorem case3PortValue32_0_3 : case3RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 32 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue32_0_0_batch).2).1))
#print axioms case3PortValue32_0_3

theorem case3PortKey32_0_3 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey32_0_3

theorem case3PortValue32_0_4 : case3RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 32 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue32_0_0_batch).2).2).1))
#print axioms case3PortValue32_0_4

theorem case3PortKey32_0_4 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey32_0_4

theorem case3PortValue32_0_5 : case3RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 32 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue32_0_0_batch).2).2).2))
#print axioms case3PortValue32_0_5

theorem case3PortKey32_0_5 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey32_0_5

theorem case3PortValues32Part0 : case3R32Part0.all case3RowOk = true := by
  simp only [case3R32Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue32_0_0, case3PortValue32_0_1, case3PortValue32_0_2, case3PortValue32_0_3, case3PortValue32_0_4, case3PortValue32_0_5]
#print axioms case3PortValues32Part0

theorem case3PortKeys32Part0 : case3R32Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R32Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey32_0_0, case3PortKey32_0_1, case3PortKey32_0_2, case3PortKey32_0_3, case3PortKey32_0_4, case3PortKey32_0_5, True.intro⟩
#print axioms case3PortKeys32Part0

theorem case3PortValues32 : case3R32.all case3RowOk = true := case3PortValues32Part0
#print axioms case3PortValues32

theorem case3PortKeys32 : case3R32.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys32Part0
#print axioms case3PortKeys32

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue33_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 33) case3BEntry69.2) && ((sparseRow (case3LookupBlock case3BlockCache 33) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 33) case3BEntry71.2))) && ((sparseRow (case3LookupBlock case3BlockCache 33) case3BEntry72.2) && ((sparseRow (case3LookupBlock case3BlockCache 33) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 33) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue33_0_0 : case3RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 33 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue33_0_0_batch).1).1))
#print axioms case3PortValue33_0_0

theorem case3PortKey33_0_0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey33_0_0

theorem case3PortValue33_0_1 : case3RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 33 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue33_0_0_batch).1).2).1))
#print axioms case3PortValue33_0_1

theorem case3PortKey33_0_1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey33_0_1

theorem case3PortValue33_0_2 : case3RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 33 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue33_0_0_batch).1).2).2))
#print axioms case3PortValue33_0_2

theorem case3PortKey33_0_2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey33_0_2

theorem case3PortValue33_0_3 : case3RowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 33 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue33_0_0_batch).2).1))
#print axioms case3PortValue33_0_3

theorem case3PortKey33_0_3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey33_0_3

theorem case3PortValue33_0_4 : case3RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 33 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue33_0_0_batch).2).2).1))
#print axioms case3PortValue33_0_4

theorem case3PortKey33_0_4 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey33_0_4

theorem case3PortValue33_0_5 : case3RowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 33 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue33_0_0_batch).2).2).2))
#print axioms case3PortValue33_0_5

theorem case3PortKey33_0_5 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey33_0_5

theorem case3PortValues33Part0 : case3R33Part0.all case3RowOk = true := by
  simp only [case3R33Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue33_0_0, case3PortValue33_0_1, case3PortValue33_0_2, case3PortValue33_0_3, case3PortValue33_0_4, case3PortValue33_0_5]
#print axioms case3PortValues33Part0

theorem case3PortKeys33Part0 : case3R33Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R33Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey33_0_0, case3PortKey33_0_1, case3PortKey33_0_2, case3PortKey33_0_3, case3PortKey33_0_4, case3PortKey33_0_5, True.intro⟩
#print axioms case3PortKeys33Part0

theorem case3PortValues33 : case3R33.all case3RowOk = true := case3PortValues33Part0
#print axioms case3PortValues33

theorem case3PortKeys33 : case3R33.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys33Part0
#print axioms case3PortKeys33

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue34_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry75.2)) && ((sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry77.2)))) = true := by decide +kernel

theorem case3PortValue34_0_0 : case3RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).1).1).1))
#print axioms case3PortValue34_0_0

theorem case3PortKey34_0_0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey34_0_0

theorem case3PortValue34_0_1 : case3RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).1).1).2))
#print axioms case3PortValue34_0_1

theorem case3PortKey34_0_1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey34_0_1

theorem case3PortValue34_0_2 : case3RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).1).2).1))
#print axioms case3PortValue34_0_2

theorem case3PortKey34_0_2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey34_0_2

theorem case3PortValue34_0_3 : case3RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).1).2).2))
#print axioms case3PortValue34_0_3

theorem case3PortKey34_0_3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey34_0_3

theorem case3PortValue34_0_4 : case3RowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).2).1).1))
#print axioms case3PortValue34_0_4

theorem case3PortKey34_0_4 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey34_0_4

theorem case3PortValue34_0_5 : case3RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).2).1).2))
#print axioms case3PortValue34_0_5

theorem case3PortKey34_0_5 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey34_0_5

theorem case3PortValue34_0_6 : case3RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).2).2).1))
#print axioms case3PortValue34_0_6

theorem case3PortKey34_0_6 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey34_0_6

theorem case3PortValue34_0_7 : case3RowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue34_0_0_batch).2).2).2))
#print axioms case3PortValue34_0_7

theorem case3PortKey34_0_7 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey34_0_7

theorem case3PortValues34Part0 : case3R34Part0.all case3RowOk = true := by
  simp only [case3R34Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue34_0_0, case3PortValue34_0_1, case3PortValue34_0_2, case3PortValue34_0_3, case3PortValue34_0_4, case3PortValue34_0_5, case3PortValue34_0_6, case3PortValue34_0_7]
#print axioms case3PortValues34Part0

theorem case3PortKeys34Part0 : case3R34Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R34Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey34_0_0, case3PortKey34_0_1, case3PortKey34_0_2, case3PortKey34_0_3, case3PortKey34_0_4, case3PortKey34_0_5, case3PortKey34_0_6, case3PortKey34_0_7, True.intro⟩
#print axioms case3PortKeys34Part0

private theorem case3PortValue34_1_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 34) case3BEntry79.2) = true := by decide +kernel

theorem case3PortValue34_1_0 : case3RowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 34 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero case3PortValue34_1_0_batch))
#print axioms case3PortValue34_1_0

theorem case3PortKey34_1_0 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey34_1_0

theorem case3PortValues34Part1 : case3R34Part1.all case3RowOk = true := by
  simp only [case3R34Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue34_1_0]
#print axioms case3PortValues34Part1

theorem case3PortKeys34Part1 : case3R34Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R34Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey34_1_0, True.intro⟩
#print axioms case3PortKeys34Part1

theorem case3PortValues34 : case3R34.all case3RowOk = true := by
  simp only [case3R34, List.all_append, Bool.true_and, case3PortValues34Part0, case3PortValues34Part1]
#print axioms case3PortValues34

theorem case3PortKeys34 : case3R34.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R34, List.all_append, Bool.true_and, case3PortKeys34Part0, case3PortKeys34Part1]
#print axioms case3PortKeys34

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue35_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue35_0_0 : case3RowOk ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).1).1).1))
#print axioms case3PortValue35_0_0

theorem case3PortKey35_0_0 : decide (((35,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey35_0_0

theorem case3PortValue35_0_1 : case3RowOk ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).1).1).2))
#print axioms case3PortValue35_0_1

theorem case3PortKey35_0_1 : decide (((35,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey35_0_1

theorem case3PortValue35_0_2 : case3RowOk ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).1).2).1))
#print axioms case3PortValue35_0_2

theorem case3PortKey35_0_2 : decide (((35,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey35_0_2

theorem case3PortValue35_0_3 : case3RowOk ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).1).2).2))
#print axioms case3PortValue35_0_3

theorem case3PortKey35_0_3 : decide (((35,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey35_0_3

theorem case3PortValue35_0_4 : case3RowOk ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).2).1).1))
#print axioms case3PortValue35_0_4

theorem case3PortKey35_0_4 : decide (((35,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey35_0_4

theorem case3PortValue35_0_5 : case3RowOk ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).2).1).2))
#print axioms case3PortValue35_0_5

theorem case3PortKey35_0_5 : decide (((35,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey35_0_5

theorem case3PortValue35_0_6 : case3RowOk ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).2).2).1))
#print axioms case3PortValue35_0_6

theorem case3PortKey35_0_6 : decide (((35,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey35_0_6

theorem case3PortValue35_0_7 : case3RowOk ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_0_0_batch).2).2).2))
#print axioms case3PortValue35_0_7

theorem case3PortKey35_0_7 : decide (((35,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey35_0_7

theorem case3PortValues35Part0 : case3R35Part0.all case3RowOk = true := by
  simp only [case3R35Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue35_0_0, case3PortValue35_0_1, case3PortValue35_0_2, case3PortValue35_0_3, case3PortValue35_0_4, case3PortValue35_0_5, case3PortValue35_0_6, case3PortValue35_0_7]
#print axioms case3PortValues35Part0

theorem case3PortKeys35Part0 : case3R35Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R35Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey35_0_0, case3PortKey35_0_1, case3PortKey35_0_2, case3PortKey35_0_3, case3PortKey35_0_4, case3PortKey35_0_5, case3PortKey35_0_6, case3PortKey35_0_7, True.intro⟩
#print axioms case3PortKeys35Part0

private theorem case3PortValue35_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry78.2)) && ((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry79.2) && ((sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry80.2) && (sparseRow (case3LookupBlock case3BlockCache 35) case3BEntry100.2)))) = true := by decide +kernel

theorem case3PortValue35_1_0 : case3RowOk ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue35_1_0_batch).1).1))
#print axioms case3PortValue35_1_0

theorem case3PortKey35_1_0 : decide (((35,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey35_1_0

theorem case3PortValue35_1_1 : case3RowOk ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue35_1_0_batch).1).2))
#print axioms case3PortValue35_1_1

theorem case3PortKey35_1_1 : decide (((35,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey35_1_1

theorem case3PortValue35_1_2 : case3RowOk ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue35_1_0_batch).2).1))
#print axioms case3PortValue35_1_2

theorem case3PortKey35_1_2 : decide (((35,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey35_1_2

theorem case3PortValue35_1_3 : case3RowOk ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_1_0_batch).2).2).1))
#print axioms case3PortValue35_1_3

theorem case3PortKey35_1_3 : decide (((35,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey35_1_3

theorem case3PortValue35_1_4 : case3RowOk ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 35 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue35_1_0_batch).2).2).2))
#print axioms case3PortValue35_1_4

theorem case3PortKey35_1_4 : decide (((35,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey35_1_4

theorem case3PortValues35Part1 : case3R35Part1.all case3RowOk = true := by
  simp only [case3R35Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue35_1_0, case3PortValue35_1_1, case3PortValue35_1_2, case3PortValue35_1_3, case3PortValue35_1_4]
#print axioms case3PortValues35Part1

theorem case3PortKeys35Part1 : case3R35Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R35Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey35_1_0, case3PortKey35_1_1, case3PortKey35_1_2, case3PortKey35_1_3, case3PortKey35_1_4, True.intro⟩
#print axioms case3PortKeys35Part1

theorem case3PortValues35 : case3R35.all case3RowOk = true := by
  simp only [case3R35, List.all_append, Bool.true_and, case3PortValues35Part0, case3PortValues35Part1]
#print axioms case3PortValues35

theorem case3PortKeys35 : case3R35.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R35, List.all_append, Bool.true_and, case3PortKeys35Part0, case3PortKeys35Part1]
#print axioms case3PortKeys35

end Conjectures.Erdos.P931.FourThree
