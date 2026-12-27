module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue24_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 24) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 24) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 24) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 24) case2BEntry54.2))) = true := by decide +kernel

theorem case2PortValue24_0_0 : case2RowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 24 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue24_0_0_batch).1).1))
#print axioms case2PortValue24_0_0

theorem case2PortKey24_0_0 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey24_0_0

theorem case2PortValue24_0_1 : case2RowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 24 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue24_0_0_batch).1).2))
#print axioms case2PortValue24_0_1

theorem case2PortKey24_0_1 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey24_0_1

theorem case2PortValue24_0_2 : case2RowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 24 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue24_0_0_batch).2).1))
#print axioms case2PortValue24_0_2

theorem case2PortKey24_0_2 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey24_0_2

theorem case2PortValue24_0_3 : case2RowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 24 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue24_0_0_batch).2).2))
#print axioms case2PortValue24_0_3

theorem case2PortKey24_0_3 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey24_0_3

theorem case2PortValues24Part0 : case2R24Part0.all case2RowOk = true := by
  simp only [case2R24Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue24_0_0, case2PortValue24_0_1, case2PortValue24_0_2, case2PortValue24_0_3]
#print axioms case2PortValues24Part0

theorem case2PortKeys24Part0 : case2R24Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R24Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey24_0_0, case2PortKey24_0_1, case2PortKey24_0_2, case2PortKey24_0_3, True.intro⟩
#print axioms case2PortKeys24Part0

theorem case2PortValues24 : case2R24.all case2RowOk = true := case2PortValues24Part0
#print axioms case2PortValues24

theorem case2PortKeys24 : case2R24.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys24Part0
#print axioms case2PortKeys24

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue25_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 25) case2BEntry51.2) && ((sparseRow (case2LookupBlock case2BlockCache 25) case2BEntry52.2) && (sparseRow (case2LookupBlock case2BlockCache 25) case2BEntry53.2))) && ((sparseRow (case2LookupBlock case2BlockCache 25) case2BEntry55.2) && ((sparseRow (case2LookupBlock case2BlockCache 25) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 25) case2BEntry56.2)))) = true := by decide +kernel

theorem case2PortValue25_0_0 : case2RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 25 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue25_0_0_batch).1).1))
#print axioms case2PortValue25_0_0

theorem case2PortKey25_0_0 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey25_0_0

theorem case2PortValue25_0_1 : case2RowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 25 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue25_0_0_batch).1).2).1))
#print axioms case2PortValue25_0_1

theorem case2PortKey25_0_1 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey25_0_1

theorem case2PortValue25_0_2 : case2RowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 25 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue25_0_0_batch).1).2).2))
#print axioms case2PortValue25_0_2

theorem case2PortKey25_0_2 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey25_0_2

theorem case2PortValue25_0_3 : case2RowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 25 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue25_0_0_batch).2).1))
#print axioms case2PortValue25_0_3

theorem case2PortKey25_0_3 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey25_0_3

theorem case2PortValue25_0_4 : case2RowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 25 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue25_0_0_batch).2).2).1))
#print axioms case2PortValue25_0_4

theorem case2PortKey25_0_4 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey25_0_4

theorem case2PortValue25_0_5 : case2RowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 25 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue25_0_0_batch).2).2).2))
#print axioms case2PortValue25_0_5

theorem case2PortKey25_0_5 : decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey25_0_5

theorem case2PortValues25Part0 : case2R25Part0.all case2RowOk = true := by
  simp only [case2R25Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue25_0_0, case2PortValue25_0_1, case2PortValue25_0_2, case2PortValue25_0_3, case2PortValue25_0_4, case2PortValue25_0_5]
#print axioms case2PortValues25Part0

theorem case2PortKeys25Part0 : case2R25Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R25Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey25_0_0, case2PortKey25_0_1, case2PortKey25_0_2, case2PortKey25_0_3, case2PortKey25_0_4, case2PortKey25_0_5, True.intro⟩
#print axioms case2PortKeys25Part0

theorem case2PortValues25 : case2R25.all case2RowOk = true := case2PortValues25Part0
#print axioms case2PortValues25

theorem case2PortKeys25 : case2R25.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys25Part0
#print axioms case2PortKeys25

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue26_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry54.2)) && ((sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry56.2) && (sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry59.2)))) = true := by decide +kernel

theorem case2PortValue26_0_0 : case2RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).1).1).1))
#print axioms case2PortValue26_0_0

theorem case2PortKey26_0_0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey26_0_0

theorem case2PortValue26_0_1 : case2RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).1).1).2))
#print axioms case2PortValue26_0_1

theorem case2PortKey26_0_1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey26_0_1

theorem case2PortValue26_0_2 : case2RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).1).2).1))
#print axioms case2PortValue26_0_2

theorem case2PortKey26_0_2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey26_0_2

theorem case2PortValue26_0_3 : case2RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).1).2).2))
#print axioms case2PortValue26_0_3

theorem case2PortKey26_0_3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey26_0_3

theorem case2PortValue26_0_4 : case2RowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).2).1).1))
#print axioms case2PortValue26_0_4

theorem case2PortKey26_0_4 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey26_0_4

theorem case2PortValue26_0_5 : case2RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).2).1).2))
#print axioms case2PortValue26_0_5

theorem case2PortKey26_0_5 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey26_0_5

theorem case2PortValue26_0_6 : case2RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).2).2).1))
#print axioms case2PortValue26_0_6

theorem case2PortKey26_0_6 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey26_0_6

theorem case2PortValue26_0_7 : case2RowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue26_0_0_batch).2).2).2))
#print axioms case2PortValue26_0_7

theorem case2PortKey26_0_7 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey26_0_7

theorem case2PortValues26Part0 : case2R26Part0.all case2RowOk = true := by
  simp only [case2R26Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue26_0_0, case2PortValue26_0_1, case2PortValue26_0_2, case2PortValue26_0_3, case2PortValue26_0_4, case2PortValue26_0_5, case2PortValue26_0_6, case2PortValue26_0_7]
#print axioms case2PortValues26Part0

theorem case2PortKeys26Part0 : case2R26Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R26Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey26_0_0, case2PortKey26_0_1, case2PortKey26_0_2, case2PortKey26_0_3, case2PortKey26_0_4, case2PortKey26_0_5, case2PortKey26_0_6, case2PortKey26_0_7, True.intro⟩
#print axioms case2PortKeys26Part0

private theorem case2PortValue26_1_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 26) case2BEntry60.2) = true := by decide +kernel

theorem case2PortValue26_1_0 : case2RowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 26 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero case2PortValue26_1_0_batch))
#print axioms case2PortValue26_1_0

theorem case2PortKey26_1_0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey26_1_0

theorem case2PortValues26Part1 : case2R26Part1.all case2RowOk = true := by
  simp only [case2R26Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue26_1_0]
#print axioms case2PortValues26Part1

theorem case2PortKeys26Part1 : case2R26Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R26Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey26_1_0, True.intro⟩
#print axioms case2PortKeys26Part1

theorem case2PortValues26 : case2R26.all case2RowOk = true := by
  simp only [case2R26, List.all_append, Bool.true_and, case2PortValues26Part0, case2PortValues26Part1]
#print axioms case2PortValues26

theorem case2PortKeys26 : case2R26.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R26, List.all_append, Bool.true_and, case2PortKeys26Part0, case2PortKeys26Part1]
#print axioms case2PortKeys26

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue27_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry56.2)))) = true := by decide +kernel

theorem case2PortValue27_0_0 : case2RowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).1).1).1))
#print axioms case2PortValue27_0_0

theorem case2PortKey27_0_0 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey27_0_0

theorem case2PortValue27_0_1 : case2RowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).1).1).2))
#print axioms case2PortValue27_0_1

theorem case2PortKey27_0_1 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey27_0_1

theorem case2PortValue27_0_2 : case2RowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).1).2).1))
#print axioms case2PortValue27_0_2

theorem case2PortKey27_0_2 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey27_0_2

theorem case2PortValue27_0_3 : case2RowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).1).2).2))
#print axioms case2PortValue27_0_3

theorem case2PortKey27_0_3 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey27_0_3

theorem case2PortValue27_0_4 : case2RowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).2).1).1))
#print axioms case2PortValue27_0_4

theorem case2PortKey27_0_4 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey27_0_4

theorem case2PortValue27_0_5 : case2RowOk ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).2).1).2))
#print axioms case2PortValue27_0_5

theorem case2PortKey27_0_5 : decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey27_0_5

theorem case2PortValue27_0_6 : case2RowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).2).2).1))
#print axioms case2PortValue27_0_6

theorem case2PortKey27_0_6 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey27_0_6

theorem case2PortValue27_0_7 : case2RowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_0_0_batch).2).2).2))
#print axioms case2PortValue27_0_7

theorem case2PortKey27_0_7 : decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey27_0_7

theorem case2PortValues27Part0 : case2R27Part0.all case2RowOk = true := by
  simp only [case2R27Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue27_0_0, case2PortValue27_0_1, case2PortValue27_0_2, case2PortValue27_0_3, case2PortValue27_0_4, case2PortValue27_0_5, case2PortValue27_0_6, case2PortValue27_0_7]
#print axioms case2PortValues27Part0

theorem case2PortKeys27Part0 : case2R27Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R27Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey27_0_0, case2PortKey27_0_1, case2PortKey27_0_2, case2PortKey27_0_3, case2PortKey27_0_4, case2PortKey27_0_5, case2PortKey27_0_6, case2PortKey27_0_7, True.intro⟩
#print axioms case2PortKeys27Part0

private theorem case2PortValue27_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry59.2) && ((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry63.2) && (sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry60.2))) && ((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry64.2) && ((sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry71.2) && (sparseRow (case2LookupBlock case2BlockCache 27) case2BEntry79.2)))) = true := by decide +kernel

theorem case2PortValue27_1_0 : case2RowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue27_1_0_batch).1).1))
#print axioms case2PortValue27_1_0

theorem case2PortKey27_1_0 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey27_1_0

theorem case2PortValue27_1_1 : case2RowOk ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_1_0_batch).1).2).1))
#print axioms case2PortValue27_1_1

theorem case2PortKey27_1_1 : decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey27_1_1

theorem case2PortValue27_1_2 : case2RowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_1_0_batch).1).2).2))
#print axioms case2PortValue27_1_2

theorem case2PortKey27_1_2 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey27_1_2

theorem case2PortValue27_1_3 : case2RowOk ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue27_1_0_batch).2).1))
#print axioms case2PortValue27_1_3

theorem case2PortKey27_1_3 : decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey27_1_3

theorem case2PortValue27_1_4 : case2RowOk ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_1_0_batch).2).2).1))
#print axioms case2PortValue27_1_4

theorem case2PortKey27_1_4 : decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey27_1_4

theorem case2PortValue27_1_5 : case2RowOk ((27,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 27 case2BEntry79 case2PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue27_1_0_batch).2).2).2))
#print axioms case2PortValue27_1_5

theorem case2PortKey27_1_5 : decide (((27,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey27_1_5

theorem case2PortValues27Part1 : case2R27Part1.all case2RowOk = true := by
  simp only [case2R27Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue27_1_0, case2PortValue27_1_1, case2PortValue27_1_2, case2PortValue27_1_3, case2PortValue27_1_4, case2PortValue27_1_5]
#print axioms case2PortValues27Part1

theorem case2PortKeys27Part1 : case2R27Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R27Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey27_1_0, case2PortKey27_1_1, case2PortKey27_1_2, case2PortKey27_1_3, case2PortKey27_1_4, case2PortKey27_1_5, True.intro⟩
#print axioms case2PortKeys27Part1

theorem case2PortValues27 : case2R27.all case2RowOk = true := by
  simp only [case2R27, List.all_append, Bool.true_and, case2PortValues27Part0, case2PortValues27Part1]
#print axioms case2PortValues27

theorem case2PortKeys27 : case2R27.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R27, List.all_append, Bool.true_and, case2PortKeys27Part0, case2PortKeys27Part1]
#print axioms case2PortKeys27

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue28_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry9.2)) && ((sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry11.2)))) = true := by decide +kernel

theorem case2PortValue28_0_0 : case2RowOk ((28,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).1).1).1))
#print axioms case2PortValue28_0_0

theorem case2PortKey28_0_0 : decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey28_0_0

theorem case2PortValue28_0_1 : case2RowOk ((28,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).1).1).2))
#print axioms case2PortValue28_0_1

theorem case2PortKey28_0_1 : decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey28_0_1

theorem case2PortValue28_0_2 : case2RowOk ((28,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).1).2).1))
#print axioms case2PortValue28_0_2

theorem case2PortKey28_0_2 : decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey28_0_2

theorem case2PortValue28_0_3 : case2RowOk ((28,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).1).2).2))
#print axioms case2PortValue28_0_3

theorem case2PortKey28_0_3 : decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey28_0_3

theorem case2PortValue28_0_4 : case2RowOk ((28,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).2).1).1))
#print axioms case2PortValue28_0_4

theorem case2PortKey28_0_4 : decide (((28,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey28_0_4

theorem case2PortValue28_0_5 : case2RowOk ((28,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).2).1).2))
#print axioms case2PortValue28_0_5

theorem case2PortKey28_0_5 : decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey28_0_5

theorem case2PortValue28_0_6 : case2RowOk ((28,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).2).2).1))
#print axioms case2PortValue28_0_6

theorem case2PortKey28_0_6 : decide (((28,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey28_0_6

theorem case2PortValue28_0_7 : case2RowOk ((28,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue28_0_0_batch).2).2).2))
#print axioms case2PortValue28_0_7

theorem case2PortKey28_0_7 : decide (((28,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey28_0_7

theorem case2PortValues28Part0 : case2R28Part0.all case2RowOk = true := by
  simp only [case2R28Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue28_0_0, case2PortValue28_0_1, case2PortValue28_0_2, case2PortValue28_0_3, case2PortValue28_0_4, case2PortValue28_0_5, case2PortValue28_0_6, case2PortValue28_0_7]
#print axioms case2PortValues28Part0

theorem case2PortKeys28Part0 : case2R28Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R28Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey28_0_0, case2PortKey28_0_1, case2PortKey28_0_2, case2PortKey28_0_3, case2PortKey28_0_4, case2PortKey28_0_5, case2PortKey28_0_6, case2PortKey28_0_7, True.intro⟩
#print axioms case2PortKeys28Part0

private theorem case2PortValue28_1_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry16.2) && (sparseRow (case2LookupBlock case2BlockCache 28) case2BEntry25.2)) = true := by decide +kernel

theorem case2PortValue28_1_0 : case2RowOk ((28,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue28_1_0_batch).1))
#print axioms case2PortValue28_1_0

theorem case2PortKey28_1_0 : decide (((28,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey28_1_0

theorem case2PortValue28_1_1 : case2RowOk ((28,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 28 case2BEntry25 case2PortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue28_1_0_batch).2))
#print axioms case2PortValue28_1_1

theorem case2PortKey28_1_1 : decide (((28,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey28_1_1

theorem case2PortValues28Part1 : case2R28Part1.all case2RowOk = true := by
  simp only [case2R28Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue28_1_0, case2PortValue28_1_1]
#print axioms case2PortValues28Part1

theorem case2PortKeys28Part1 : case2R28Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R28Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey28_1_0, case2PortKey28_1_1, True.intro⟩
#print axioms case2PortKeys28Part1

theorem case2PortValues28 : case2R28.all case2RowOk = true := by
  simp only [case2R28, List.all_append, Bool.true_and, case2PortValues28Part0, case2PortValues28Part1]
#print axioms case2PortValues28

theorem case2PortKeys28 : case2R28.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R28, List.all_append, Bool.true_and, case2PortKeys28Part0, case2PortKeys28Part1]
#print axioms case2PortKeys28

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue29_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 29) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 29) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 29) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 29) case2BEntry9.2))) = true := by decide +kernel

theorem case2PortValue29_0_0 : case2RowOk ((29,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 29 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue29_0_0_batch).1).1))
#print axioms case2PortValue29_0_0

theorem case2PortKey29_0_0 : decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey29_0_0

theorem case2PortValue29_0_1 : case2RowOk ((29,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 29 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue29_0_0_batch).1).2))
#print axioms case2PortValue29_0_1

theorem case2PortKey29_0_1 : decide (((29,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey29_0_1

theorem case2PortValue29_0_2 : case2RowOk ((29,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 29 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue29_0_0_batch).2).1))
#print axioms case2PortValue29_0_2

theorem case2PortKey29_0_2 : decide (((29,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey29_0_2

theorem case2PortValue29_0_3 : case2RowOk ((29,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 29 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue29_0_0_batch).2).2))
#print axioms case2PortValue29_0_3

theorem case2PortKey29_0_3 : decide (((29,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey29_0_3

theorem case2PortValues29Part0 : case2R29Part0.all case2RowOk = true := by
  simp only [case2R29Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue29_0_0, case2PortValue29_0_1, case2PortValue29_0_2, case2PortValue29_0_3]
#print axioms case2PortValues29Part0

theorem case2PortKeys29Part0 : case2R29Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R29Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey29_0_0, case2PortKey29_0_1, case2PortKey29_0_2, case2PortKey29_0_3, True.intro⟩
#print axioms case2PortKeys29Part0

theorem case2PortValues29 : case2R29.all case2RowOk = true := case2PortValues29Part0
#print axioms case2PortValues29

theorem case2PortKeys29 : case2R29.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys29Part0
#print axioms case2PortKeys29

end Conjectures.Erdos.P931.FourThree
