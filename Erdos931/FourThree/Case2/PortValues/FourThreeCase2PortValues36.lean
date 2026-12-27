module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue36_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 36) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 36) case2BEntry1.2)) = true := by decide +kernel

theorem case2PortValue36_0_0 : case2RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 36 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue36_0_0_batch).1))
#print axioms case2PortValue36_0_0

theorem case2PortKey36_0_0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey36_0_0

theorem case2PortValue36_0_1 : case2RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 36 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue36_0_0_batch).2))
#print axioms case2PortValue36_0_1

theorem case2PortKey36_0_1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey36_0_1

theorem case2PortValues36Part0 : case2R36Part0.all case2RowOk = true := by
  simp only [case2R36Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue36_0_0, case2PortValue36_0_1]
#print axioms case2PortValues36Part0

theorem case2PortKeys36Part0 : case2R36Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R36Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey36_0_0, case2PortKey36_0_1, True.intro⟩
#print axioms case2PortKeys36Part0

theorem case2PortValues36 : case2R36.all case2RowOk = true := case2PortValues36Part0
#print axioms case2PortValues36

theorem case2PortKeys36 : case2R36.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys36Part0
#print axioms case2PortKeys36

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues37 : case2R37.all case2RowOk = true := rfl
#print axioms case2PortValues37

theorem case2PortKeys37 : case2R37.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys37

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue38_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 38) case2BEntry51.2) = true := by decide +kernel

theorem case2PortValue38_0_0 : case2RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 38 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero case2PortValue38_0_0_batch))
#print axioms case2PortValue38_0_0

theorem case2PortKey38_0_0 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey38_0_0

theorem case2PortValues38Part0 : case2R38Part0.all case2RowOk = true := by
  simp only [case2R38Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue38_0_0]
#print axioms case2PortValues38Part0

theorem case2PortKeys38Part0 : case2R38Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R38Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey38_0_0, True.intro⟩
#print axioms case2PortKeys38Part0

theorem case2PortValues38 : case2R38.all case2RowOk = true := case2PortValues38Part0
#print axioms case2PortValues38

theorem case2PortKeys38 : case2R38.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys38Part0
#print axioms case2PortKeys38

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue39_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 39) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 39) case2BEntry52.2)) = true := by decide +kernel

theorem case2PortValue39_0_0 : case2RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 39 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue39_0_0_batch).1))
#print axioms case2PortValue39_0_0

theorem case2PortKey39_0_0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey39_0_0

theorem case2PortValue39_0_1 : case2RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 39 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue39_0_0_batch).2))
#print axioms case2PortValue39_0_1

theorem case2PortKey39_0_1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey39_0_1

theorem case2PortValues39Part0 : case2R39Part0.all case2RowOk = true := by
  simp only [case2R39Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue39_0_0, case2PortValue39_0_1]
#print axioms case2PortValues39Part0

theorem case2PortKeys39Part0 : case2R39Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R39Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey39_0_0, case2PortKey39_0_1, True.intro⟩
#print axioms case2PortKeys39Part0

theorem case2PortValues39 : case2R39.all case2RowOk = true := case2PortValues39Part0
#print axioms case2PortValues39

theorem case2PortKeys39 : case2R39.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys39Part0
#print axioms case2PortKeys39

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue40_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 40) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 40) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 40) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 40) case2BEntry54.2))) = true := by decide +kernel

theorem case2PortValue40_0_0 : case2RowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 40 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue40_0_0_batch).1).1))
#print axioms case2PortValue40_0_0

theorem case2PortKey40_0_0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey40_0_0

theorem case2PortValue40_0_1 : case2RowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 40 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue40_0_0_batch).1).2))
#print axioms case2PortValue40_0_1

theorem case2PortKey40_0_1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey40_0_1

theorem case2PortValue40_0_2 : case2RowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 40 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue40_0_0_batch).2).1))
#print axioms case2PortValue40_0_2

theorem case2PortKey40_0_2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey40_0_2

theorem case2PortValue40_0_3 : case2RowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 40 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue40_0_0_batch).2).2))
#print axioms case2PortValue40_0_3

theorem case2PortKey40_0_3 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey40_0_3

theorem case2PortValues40Part0 : case2R40Part0.all case2RowOk = true := by
  simp only [case2R40Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue40_0_0, case2PortValue40_0_1, case2PortValue40_0_2, case2PortValue40_0_3]
#print axioms case2PortValues40Part0

theorem case2PortKeys40Part0 : case2R40Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R40Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey40_0_0, case2PortKey40_0_1, case2PortKey40_0_2, case2PortKey40_0_3, True.intro⟩
#print axioms case2PortKeys40Part0

theorem case2PortValues40 : case2R40.all case2RowOk = true := case2PortValues40Part0
#print axioms case2PortValues40

theorem case2PortKeys40 : case2R40.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys40Part0
#print axioms case2PortKeys40

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue41_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 41) case2BEntry51.2) && ((sparseRow (case2LookupBlock case2BlockCache 41) case2BEntry52.2) && (sparseRow (case2LookupBlock case2BlockCache 41) case2BEntry53.2))) && ((sparseRow (case2LookupBlock case2BlockCache 41) case2BEntry55.2) && ((sparseRow (case2LookupBlock case2BlockCache 41) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 41) case2BEntry56.2)))) = true := by decide +kernel

theorem case2PortValue41_0_0 : case2RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 41 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue41_0_0_batch).1).1))
#print axioms case2PortValue41_0_0

theorem case2PortKey41_0_0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey41_0_0

theorem case2PortValue41_0_1 : case2RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 41 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue41_0_0_batch).1).2).1))
#print axioms case2PortValue41_0_1

theorem case2PortKey41_0_1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey41_0_1

theorem case2PortValue41_0_2 : case2RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 41 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue41_0_0_batch).1).2).2))
#print axioms case2PortValue41_0_2

theorem case2PortKey41_0_2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey41_0_2

theorem case2PortValue41_0_3 : case2RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 41 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue41_0_0_batch).2).1))
#print axioms case2PortValue41_0_3

theorem case2PortKey41_0_3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey41_0_3

theorem case2PortValue41_0_4 : case2RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 41 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue41_0_0_batch).2).2).1))
#print axioms case2PortValue41_0_4

theorem case2PortKey41_0_4 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey41_0_4

theorem case2PortValue41_0_5 : case2RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 41 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue41_0_0_batch).2).2).2))
#print axioms case2PortValue41_0_5

theorem case2PortKey41_0_5 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey41_0_5

theorem case2PortValues41Part0 : case2R41Part0.all case2RowOk = true := by
  simp only [case2R41Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue41_0_0, case2PortValue41_0_1, case2PortValue41_0_2, case2PortValue41_0_3, case2PortValue41_0_4, case2PortValue41_0_5]
#print axioms case2PortValues41Part0

theorem case2PortKeys41Part0 : case2R41Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R41Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey41_0_0, case2PortKey41_0_1, case2PortKey41_0_2, case2PortKey41_0_3, case2PortKey41_0_4, case2PortKey41_0_5, True.intro⟩
#print axioms case2PortKeys41Part0

theorem case2PortValues41 : case2R41.all case2RowOk = true := case2PortValues41Part0
#print axioms case2PortValues41

theorem case2PortKeys41 : case2R41.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys41Part0
#print axioms case2PortKeys41

end Conjectures.Erdos.P931.FourThree
