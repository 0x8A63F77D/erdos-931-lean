module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue36_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry11.2)) && ((sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry13.2)))) = true := by decide +kernel

theorem case3PortValue36_0_0 : case3RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).1).1).1))
#print axioms case3PortValue36_0_0

theorem case3PortKey36_0_0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey36_0_0

theorem case3PortValue36_0_1 : case3RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).1).1).2))
#print axioms case3PortValue36_0_1

theorem case3PortKey36_0_1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey36_0_1

theorem case3PortValue36_0_2 : case3RowOk ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).1).2).1))
#print axioms case3PortValue36_0_2

theorem case3PortKey36_0_2 : decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey36_0_2

theorem case3PortValue36_0_3 : case3RowOk ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).1).2).2))
#print axioms case3PortValue36_0_3

theorem case3PortKey36_0_3 : decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey36_0_3

theorem case3PortValue36_0_4 : case3RowOk ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).2).1).1))
#print axioms case3PortValue36_0_4

theorem case3PortKey36_0_4 : decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey36_0_4

theorem case3PortValue36_0_5 : case3RowOk ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).2).1).2))
#print axioms case3PortValue36_0_5

theorem case3PortKey36_0_5 : decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey36_0_5

theorem case3PortValue36_0_6 : case3RowOk ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).2).2).1))
#print axioms case3PortValue36_0_6

theorem case3PortKey36_0_6 : decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey36_0_6

theorem case3PortValue36_0_7 : case3RowOk ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue36_0_0_batch).2).2).2))
#print axioms case3PortValue36_0_7

theorem case3PortKey36_0_7 : decide (((36,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey36_0_7

theorem case3PortValues36Part0 : case3R36Part0.all case3RowOk = true := by
  simp only [case3R36Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue36_0_0, case3PortValue36_0_1, case3PortValue36_0_2, case3PortValue36_0_3, case3PortValue36_0_4, case3PortValue36_0_5, case3PortValue36_0_6, case3PortValue36_0_7]
#print axioms case3PortValues36Part0

theorem case3PortKeys36Part0 : case3R36Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R36Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey36_0_0, case3PortKey36_0_1, case3PortKey36_0_2, case3PortKey36_0_3, case3PortKey36_0_4, case3PortKey36_0_5, case3PortKey36_0_6, case3PortKey36_0_7, True.intro⟩
#print axioms case3PortKeys36Part0

private theorem case3PortValue36_1_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 36) case3BEntry20.2) = true := by decide +kernel

theorem case3PortValue36_1_0 : case3RowOk ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 36 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero case3PortValue36_1_0_batch))
#print axioms case3PortValue36_1_0

theorem case3PortKey36_1_0 : decide (((36,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey36_1_0

theorem case3PortValues36Part1 : case3R36Part1.all case3RowOk = true := by
  simp only [case3R36Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue36_1_0]
#print axioms case3PortValues36Part1

theorem case3PortKeys36Part1 : case3R36Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R36Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey36_1_0, True.intro⟩
#print axioms case3PortKeys36Part1

theorem case3PortValues36 : case3R36.all case3RowOk = true := by
  simp only [case3R36, List.all_append, Bool.true_and, case3PortValues36Part0, case3PortValues36Part1]
#print axioms case3PortValues36

theorem case3PortKeys36 : case3R36.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R36, List.all_append, Bool.true_and, case3PortKeys36Part0, case3PortKeys36Part1]
#print axioms case3PortKeys36

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue37_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 37) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 37) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 37) case3BEntry2.2) && ((sparseRow (case3LookupBlock case3BlockCache 37) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 37) case3BEntry69.2)))) = true := by decide +kernel

theorem case3PortValue37_0_0 : case3RowOk ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 37 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue37_0_0_batch).1).1))
#print axioms case3PortValue37_0_0

theorem case3PortKey37_0_0 : decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey37_0_0

theorem case3PortValue37_0_1 : case3RowOk ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 37 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue37_0_0_batch).1).2))
#print axioms case3PortValue37_0_1

theorem case3PortKey37_0_1 : decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey37_0_1

theorem case3PortValue37_0_2 : case3RowOk ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 37 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue37_0_0_batch).2).1))
#print axioms case3PortValue37_0_2

theorem case3PortKey37_0_2 : decide (((37,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey37_0_2

theorem case3PortValue37_0_3 : case3RowOk ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 37 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue37_0_0_batch).2).2).1))
#print axioms case3PortValue37_0_3

theorem case3PortKey37_0_3 : decide (((37,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey37_0_3

theorem case3PortValue37_0_4 : case3RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 37 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue37_0_0_batch).2).2).2))
#print axioms case3PortValue37_0_4

theorem case3PortKey37_0_4 : decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey37_0_4

theorem case3PortValues37Part0 : case3R37Part0.all case3RowOk = true := by
  simp only [case3R37Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue37_0_0, case3PortValue37_0_1, case3PortValue37_0_2, case3PortValue37_0_3, case3PortValue37_0_4]
#print axioms case3PortValues37Part0

theorem case3PortKeys37Part0 : case3R37Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R37Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey37_0_0, case3PortKey37_0_1, case3PortKey37_0_2, case3PortKey37_0_3, case3PortKey37_0_4, True.intro⟩
#print axioms case3PortKeys37Part0

theorem case3PortValues37 : case3R37.all case3RowOk = true := case3PortValues37Part0
#print axioms case3PortValues37

theorem case3PortKeys37 : case3R37.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys37Part0
#print axioms case3PortKeys37

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue38_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 38) case3BEntry0.2) && ((sparseRow (case3LookupBlock case3BlockCache 38) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 38) case3BEntry70.2))) = true := by decide +kernel

theorem case3PortValue38_0_0 : case3RowOk ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 38 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue38_0_0_batch).1))
#print axioms case3PortValue38_0_0

theorem case3PortKey38_0_0 : decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey38_0_0

theorem case3PortValue38_0_1 : case3RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 38 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue38_0_0_batch).2).1))
#print axioms case3PortValue38_0_1

theorem case3PortKey38_0_1 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey38_0_1

theorem case3PortValue38_0_2 : case3RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 38 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue38_0_0_batch).2).2))
#print axioms case3PortValue38_0_2

theorem case3PortKey38_0_2 : decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey38_0_2

theorem case3PortValues38Part0 : case3R38Part0.all case3RowOk = true := by
  simp only [case3R38Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue38_0_0, case3PortValue38_0_1, case3PortValue38_0_2]
#print axioms case3PortValues38Part0

theorem case3PortKeys38Part0 : case3R38Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R38Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey38_0_0, case3PortKey38_0_1, case3PortKey38_0_2, True.intro⟩
#print axioms case3PortKeys38Part0

theorem case3PortValues38 : case3R38.all case3RowOk = true := case3PortValues38Part0
#print axioms case3PortValues38

theorem case3PortKeys38 : case3R38.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys38Part0
#print axioms case3PortKeys38

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue39_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 39) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 39) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 39) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 39) case3BEntry75.2))) = true := by decide +kernel

theorem case3PortValue39_0_0 : case3RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 39 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue39_0_0_batch).1).1))
#print axioms case3PortValue39_0_0

theorem case3PortKey39_0_0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey39_0_0

theorem case3PortValue39_0_1 : case3RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 39 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue39_0_0_batch).1).2))
#print axioms case3PortValue39_0_1

theorem case3PortKey39_0_1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey39_0_1

theorem case3PortValue39_0_2 : case3RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 39 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue39_0_0_batch).2).1))
#print axioms case3PortValue39_0_2

theorem case3PortKey39_0_2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey39_0_2

theorem case3PortValue39_0_3 : case3RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 39 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue39_0_0_batch).2).2))
#print axioms case3PortValue39_0_3

theorem case3PortKey39_0_3 : decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey39_0_3

theorem case3PortValues39Part0 : case3R39Part0.all case3RowOk = true := by
  simp only [case3R39Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue39_0_0, case3PortValue39_0_1, case3PortValue39_0_2, case3PortValue39_0_3]
#print axioms case3PortValues39Part0

theorem case3PortKeys39Part0 : case3R39Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R39Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey39_0_0, case3PortKey39_0_1, case3PortKey39_0_2, case3PortKey39_0_3, True.intro⟩
#print axioms case3PortKeys39Part0

theorem case3PortValues39 : case3R39.all case3RowOk = true := case3PortValues39Part0
#print axioms case3PortValues39

theorem case3PortKeys39 : case3R39.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys39Part0
#print axioms case3PortKeys39

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue40_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 40) case3BEntry69.2) && ((sparseRow (case3LookupBlock case3BlockCache 40) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 40) case3BEntry71.2))) && ((sparseRow (case3LookupBlock case3BlockCache 40) case3BEntry72.2) && ((sparseRow (case3LookupBlock case3BlockCache 40) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 40) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue40_0_0 : case3RowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 40 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue40_0_0_batch).1).1))
#print axioms case3PortValue40_0_0

theorem case3PortKey40_0_0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey40_0_0

theorem case3PortValue40_0_1 : case3RowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 40 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue40_0_0_batch).1).2).1))
#print axioms case3PortValue40_0_1

theorem case3PortKey40_0_1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey40_0_1

theorem case3PortValue40_0_2 : case3RowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 40 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue40_0_0_batch).1).2).2))
#print axioms case3PortValue40_0_2

theorem case3PortKey40_0_2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey40_0_2

theorem case3PortValue40_0_3 : case3RowOk ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 40 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue40_0_0_batch).2).1))
#print axioms case3PortValue40_0_3

theorem case3PortKey40_0_3 : decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey40_0_3

theorem case3PortValue40_0_4 : case3RowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 40 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue40_0_0_batch).2).2).1))
#print axioms case3PortValue40_0_4

theorem case3PortKey40_0_4 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey40_0_4

theorem case3PortValue40_0_5 : case3RowOk ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 40 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue40_0_0_batch).2).2).2))
#print axioms case3PortValue40_0_5

theorem case3PortKey40_0_5 : decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey40_0_5

theorem case3PortValues40Part0 : case3R40Part0.all case3RowOk = true := by
  simp only [case3R40Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue40_0_0, case3PortValue40_0_1, case3PortValue40_0_2, case3PortValue40_0_3, case3PortValue40_0_4, case3PortValue40_0_5]
#print axioms case3PortValues40Part0

theorem case3PortKeys40Part0 : case3R40Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R40Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey40_0_0, case3PortKey40_0_1, case3PortKey40_0_2, case3PortKey40_0_3, case3PortKey40_0_4, case3PortKey40_0_5, True.intro⟩
#print axioms case3PortKeys40Part0

theorem case3PortValues40 : case3R40.all case3RowOk = true := case3PortValues40Part0
#print axioms case3PortValues40

theorem case3PortKeys40 : case3R40.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys40Part0
#print axioms case3PortKeys40

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue41_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry75.2)) && ((sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry77.2)))) = true := by decide +kernel

theorem case3PortValue41_0_0 : case3RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).1).1).1))
#print axioms case3PortValue41_0_0

theorem case3PortKey41_0_0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey41_0_0

theorem case3PortValue41_0_1 : case3RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).1).1).2))
#print axioms case3PortValue41_0_1

theorem case3PortKey41_0_1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey41_0_1

theorem case3PortValue41_0_2 : case3RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).1).2).1))
#print axioms case3PortValue41_0_2

theorem case3PortKey41_0_2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey41_0_2

theorem case3PortValue41_0_3 : case3RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).1).2).2))
#print axioms case3PortValue41_0_3

theorem case3PortKey41_0_3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey41_0_3

theorem case3PortValue41_0_4 : case3RowOk ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).2).1).1))
#print axioms case3PortValue41_0_4

theorem case3PortKey41_0_4 : decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey41_0_4

theorem case3PortValue41_0_5 : case3RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).2).1).2))
#print axioms case3PortValue41_0_5

theorem case3PortKey41_0_5 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey41_0_5

theorem case3PortValue41_0_6 : case3RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).2).2).1))
#print axioms case3PortValue41_0_6

theorem case3PortKey41_0_6 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey41_0_6

theorem case3PortValue41_0_7 : case3RowOk ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue41_0_0_batch).2).2).2))
#print axioms case3PortValue41_0_7

theorem case3PortKey41_0_7 : decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey41_0_7

theorem case3PortValues41Part0 : case3R41Part0.all case3RowOk = true := by
  simp only [case3R41Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue41_0_0, case3PortValue41_0_1, case3PortValue41_0_2, case3PortValue41_0_3, case3PortValue41_0_4, case3PortValue41_0_5, case3PortValue41_0_6, case3PortValue41_0_7]
#print axioms case3PortValues41Part0

theorem case3PortKeys41Part0 : case3R41Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R41Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey41_0_0, case3PortKey41_0_1, case3PortKey41_0_2, case3PortKey41_0_3, case3PortKey41_0_4, case3PortKey41_0_5, case3PortKey41_0_6, case3PortKey41_0_7, True.intro⟩
#print axioms case3PortKeys41Part0

private theorem case3PortValue41_1_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 41) case3BEntry79.2) = true := by decide +kernel

theorem case3PortValue41_1_0 : case3RowOk ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 41 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero case3PortValue41_1_0_batch))
#print axioms case3PortValue41_1_0

theorem case3PortKey41_1_0 : decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey41_1_0

theorem case3PortValues41Part1 : case3R41Part1.all case3RowOk = true := by
  simp only [case3R41Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue41_1_0]
#print axioms case3PortValues41Part1

theorem case3PortKeys41Part1 : case3R41Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R41Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey41_1_0, True.intro⟩
#print axioms case3PortKeys41Part1

theorem case3PortValues41 : case3R41.all case3RowOk = true := by
  simp only [case3R41, List.all_append, Bool.true_and, case3PortValues41Part0, case3PortValues41Part1]
#print axioms case3PortValues41

theorem case3PortKeys41 : case3R41.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R41, List.all_append, Bool.true_and, case3PortKeys41Part0, case3PortKeys41Part1]
#print axioms case3PortKeys41

end Conjectures.Erdos.P931.FourThree
