module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue6_0_0 : case2RowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry51 case2PortBLookup51 (by decide +kernel)
#print axioms case2PortValue6_0_0

theorem case2PortKey6_0_0 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey6_0_0

theorem case2PortValue6_0_1 : case2RowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry52 case2PortBLookup52 (by decide +kernel)
#print axioms case2PortValue6_0_1

theorem case2PortKey6_0_1 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey6_0_1

theorem case2PortValue6_0_2 : case2RowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry53 case2PortBLookup53 (by decide +kernel)
#print axioms case2PortValue6_0_2

theorem case2PortKey6_0_2 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey6_0_2

theorem case2PortValue6_0_3 : case2RowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry55 case2PortBLookup55 (by decide +kernel)
#print axioms case2PortValue6_0_3

theorem case2PortKey6_0_3 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey6_0_3

theorem case2PortValue6_0_4 : case2RowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry58 case2PortBLookup58 (by decide +kernel)
#print axioms case2PortValue6_0_4

theorem case2PortKey6_0_4 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey6_0_4

theorem case2PortValue6_0_5 : case2RowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry62 case2PortBLookup62 (by decide +kernel)
#print axioms case2PortValue6_0_5

theorem case2PortKey6_0_5 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey6_0_5

theorem case2PortValue6_0_6 : case2RowOk ((6,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry67 case2PortBLookup67 (by decide +kernel)
#print axioms case2PortValue6_0_6

theorem case2PortKey6_0_6 : decide (((6,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey6_0_6

theorem case2PortValue6_0_7 : case2RowOk ((6,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry75 case2PortBLookup75 (by decide +kernel)
#print axioms case2PortValue6_0_7

theorem case2PortKey6_0_7 : decide (((6,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem75)
#print axioms case2PortKey6_0_7

theorem case2PortValues6Part0 : case2R6Part0.all case2RowOk = true := by
  simp only [case2R6Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_0_0, case2PortValue6_0_1, case2PortValue6_0_2, case2PortValue6_0_3, case2PortValue6_0_4, case2PortValue6_0_5, case2PortValue6_0_6, case2PortValue6_0_7]
#print axioms case2PortValues6Part0

theorem case2PortKeys6Part0 : case2R6Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_0_0, case2PortKey6_0_1, case2PortKey6_0_2, case2PortKey6_0_3, case2PortKey6_0_4, case2PortKey6_0_5, case2PortKey6_0_6, case2PortKey6_0_7, True.intro⟩
#print axioms case2PortKeys6Part0

theorem case2PortValue6_1_0 : case2RowOk ((6,⟨1,1,1,1,8,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry86 case2PortBLookup86 (by decide +kernel)
#print axioms case2PortValue6_1_0

theorem case2PortKey6_1_0 : decide (((6,⟨1,1,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem86)
#print axioms case2PortKey6_1_0

theorem case2PortValue6_1_1 : case2RowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry54 case2PortBLookup54 (by decide +kernel)
#print axioms case2PortValue6_1_1

theorem case2PortKey6_1_1 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey6_1_1

theorem case2PortValue6_1_2 : case2RowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry56 case2PortBLookup56 (by decide +kernel)
#print axioms case2PortValue6_1_2

theorem case2PortKey6_1_2 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey6_1_2

theorem case2PortValue6_1_3 : case2RowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry59 case2PortBLookup59 (by decide +kernel)
#print axioms case2PortValue6_1_3

theorem case2PortKey6_1_3 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey6_1_3

theorem case2PortValue6_1_4 : case2RowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry63 case2PortBLookup63 (by decide +kernel)
#print axioms case2PortValue6_1_4

theorem case2PortKey6_1_4 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey6_1_4

theorem case2PortValue6_1_5 : case2RowOk ((6,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry68 case2PortBLookup68 (by decide +kernel)
#print axioms case2PortValue6_1_5

theorem case2PortKey6_1_5 : decide (((6,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey6_1_5

theorem case2PortValue6_1_6 : case2RowOk ((6,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry76 case2PortBLookup76 (by decide +kernel)
#print axioms case2PortValue6_1_6

theorem case2PortKey6_1_6 : decide (((6,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem76)
#print axioms case2PortKey6_1_6

theorem case2PortValue6_1_7 : case2RowOk ((6,⟨1,1,1,1,6,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry87 case2PortBLookup87 (by decide +kernel)
#print axioms case2PortValue6_1_7

theorem case2PortKey6_1_7 : decide (((6,⟨1,1,1,1,6,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem87)
#print axioms case2PortKey6_1_7

theorem case2PortValues6Part1 : case2R6Part1.all case2RowOk = true := by
  simp only [case2R6Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_1_0, case2PortValue6_1_1, case2PortValue6_1_2, case2PortValue6_1_3, case2PortValue6_1_4, case2PortValue6_1_5, case2PortValue6_1_6, case2PortValue6_1_7]
#print axioms case2PortValues6Part1

theorem case2PortKeys6Part1 : case2R6Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_1_0, case2PortKey6_1_1, case2PortKey6_1_2, case2PortKey6_1_3, case2PortKey6_1_4, case2PortKey6_1_5, case2PortKey6_1_6, case2PortKey6_1_7, True.intro⟩
#print axioms case2PortKeys6Part1

theorem case2PortValue6_2_0 : case2RowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry60 case2PortBLookup60 (by decide +kernel)
#print axioms case2PortValue6_2_0

theorem case2PortKey6_2_0 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey6_2_0

theorem case2PortValue6_2_1 : case2RowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry64 case2PortBLookup64 (by decide +kernel)
#print axioms case2PortValue6_2_1

theorem case2PortKey6_2_1 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey6_2_1

theorem case2PortValue6_2_2 : case2RowOk ((6,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry69 case2PortBLookup69 (by decide +kernel)
#print axioms case2PortValue6_2_2

theorem case2PortKey6_2_2 : decide (((6,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey6_2_2

theorem case2PortValue6_2_3 : case2RowOk ((6,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry77 case2PortBLookup77 (by decide +kernel)
#print axioms case2PortValue6_2_3

theorem case2PortKey6_2_3 : decide (((6,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem77)
#print axioms case2PortKey6_2_3

theorem case2PortValue6_2_4 : case2RowOk ((6,⟨1,1,1,1,4,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry88 case2PortBLookup88 (by decide +kernel)
#print axioms case2PortValue6_2_4

theorem case2PortKey6_2_4 : decide (((6,⟨1,1,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem88)
#print axioms case2PortKey6_2_4

theorem case2PortValue6_2_5 : case2RowOk ((6,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry70 case2PortBLookup70 (by decide +kernel)
#print axioms case2PortValue6_2_5

theorem case2PortKey6_2_5 : decide (((6,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey6_2_5

theorem case2PortValue6_2_6 : case2RowOk ((6,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry78 case2PortBLookup78 (by decide +kernel)
#print axioms case2PortValue6_2_6

theorem case2PortKey6_2_6 : decide (((6,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem78)
#print axioms case2PortKey6_2_6

theorem case2PortValue6_2_7 : case2RowOk ((6,⟨1,1,1,1,2,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry89 case2PortBLookup89 (by decide +kernel)
#print axioms case2PortValue6_2_7

theorem case2PortKey6_2_7 : decide (((6,⟨1,1,1,1,2,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem89)
#print axioms case2PortKey6_2_7

theorem case2PortValues6Part2 : case2R6Part2.all case2RowOk = true := by
  simp only [case2R6Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_2_0, case2PortValue6_2_1, case2PortValue6_2_2, case2PortValue6_2_3, case2PortValue6_2_4, case2PortValue6_2_5, case2PortValue6_2_6, case2PortValue6_2_7]
#print axioms case2PortValues6Part2

theorem case2PortKeys6Part2 : case2R6Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_2_0, case2PortKey6_2_1, case2PortKey6_2_2, case2PortKey6_2_3, case2PortKey6_2_4, case2PortKey6_2_5, case2PortKey6_2_6, case2PortKey6_2_7, True.intro⟩
#print axioms case2PortKeys6Part2

theorem case2PortValue6_3_0 : case2RowOk ((6,⟨1,1,1,1,0,4⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry90 case2PortBLookup90 (by decide +kernel)
#print axioms case2PortValue6_3_0

theorem case2PortKey6_3_0 : decide (((6,⟨1,1,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem90)
#print axioms case2PortKey6_3_0

theorem case2PortValue6_3_1 : case2RowOk ((6,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry71 case2PortBLookup71 (by decide +kernel)
#print axioms case2PortValue6_3_1

theorem case2PortKey6_3_1 : decide (((6,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey6_3_1

theorem case2PortValue6_3_2 : case2RowOk ((6,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry79 case2PortBLookup79 (by decide +kernel)
#print axioms case2PortValue6_3_2

theorem case2PortKey6_3_2 : decide (((6,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey6_3_2

theorem case2PortValue6_3_3 : case2RowOk ((6,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry80 case2PortBLookup80 (by decide +kernel)
#print axioms case2PortValue6_3_3

theorem case2PortKey6_3_3 : decide (((6,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem80)
#print axioms case2PortKey6_3_3

theorem case2PortValue6_3_4 : case2RowOk ((6,⟨1,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry91 case2PortBLookup91 (by decide +kernel)
#print axioms case2PortValue6_3_4

theorem case2PortKey6_3_4 : decide (((6,⟨1,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem91)
#print axioms case2PortKey6_3_4

theorem case2PortValue6_3_5 : case2RowOk ((6,⟨1,1,1,2,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry92 case2PortBLookup92 (by decide +kernel)
#print axioms case2PortValue6_3_5

theorem case2PortKey6_3_5 : decide (((6,⟨1,1,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem92)
#print axioms case2PortKey6_3_5

theorem case2PortValue6_3_6 : case2RowOk ((6,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry81 case2PortBLookup81 (by decide +kernel)
#print axioms case2PortValue6_3_6

theorem case2PortKey6_3_6 : decide (((6,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem81)
#print axioms case2PortKey6_3_6

theorem case2PortValue6_3_7 : case2RowOk ((6,⟨1,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry93 case2PortBLookup93 (by decide +kernel)
#print axioms case2PortValue6_3_7

theorem case2PortKey6_3_7 : decide (((6,⟨1,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem93)
#print axioms case2PortKey6_3_7

theorem case2PortValues6Part3 : case2R6Part3.all case2RowOk = true := by
  simp only [case2R6Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_3_0, case2PortValue6_3_1, case2PortValue6_3_2, case2PortValue6_3_3, case2PortValue6_3_4, case2PortValue6_3_5, case2PortValue6_3_6, case2PortValue6_3_7]
#print axioms case2PortValues6Part3

theorem case2PortKeys6Part3 : case2R6Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_3_0, case2PortKey6_3_1, case2PortKey6_3_2, case2PortKey6_3_3, case2PortKey6_3_4, case2PortKey6_3_5, case2PortKey6_3_6, case2PortKey6_3_7, True.intro⟩
#print axioms case2PortKeys6Part3

theorem case2PortValue6_4_0 : case2RowOk ((6,⟨1,1,1,2,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry94 case2PortBLookup94 (by decide +kernel)
#print axioms case2PortValue6_4_0

theorem case2PortKey6_4_0 : decide (((6,⟨1,1,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem94)
#print axioms case2PortKey6_4_0

theorem case2PortValue6_4_1 : case2RowOk ((6,⟨1,1,1,2,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry95 case2PortBLookup95 (by decide +kernel)
#print axioms case2PortValue6_4_1

theorem case2PortKey6_4_1 : decide (((6,⟨1,1,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem95)
#print axioms case2PortKey6_4_1

theorem case2PortValue6_4_2 : case2RowOk ((6,⟨1,1,1,3,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry96 case2PortBLookup96 (by decide +kernel)
#print axioms case2PortValue6_4_2

theorem case2PortKey6_4_2 : decide (((6,⟨1,1,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem96)
#print axioms case2PortKey6_4_2

theorem case2PortValue6_4_3 : case2RowOk ((6,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry57 case2PortBLookup57 (by decide +kernel)
#print axioms case2PortValue6_4_3

theorem case2PortKey6_4_3 : decide (((6,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey6_4_3

theorem case2PortValue6_4_4 : case2RowOk ((6,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry61 case2PortBLookup61 (by decide +kernel)
#print axioms case2PortValue6_4_4

theorem case2PortKey6_4_4 : decide (((6,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey6_4_4

theorem case2PortValue6_4_5 : case2RowOk ((6,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry65 case2PortBLookup65 (by decide +kernel)
#print axioms case2PortValue6_4_5

theorem case2PortKey6_4_5 : decide (((6,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey6_4_5

theorem case2PortValue6_4_6 : case2RowOk ((6,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry72 case2PortBLookup72 (by decide +kernel)
#print axioms case2PortValue6_4_6

theorem case2PortKey6_4_6 : decide (((6,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem72)
#print axioms case2PortKey6_4_6

theorem case2PortValue6_4_7 : case2RowOk ((6,⟨1,1,2,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry82 case2PortBLookup82 (by decide +kernel)
#print axioms case2PortValue6_4_7

theorem case2PortKey6_4_7 : decide (((6,⟨1,1,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem82)
#print axioms case2PortKey6_4_7

theorem case2PortValues6Part4 : case2R6Part4.all case2RowOk = true := by
  simp only [case2R6Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_4_0, case2PortValue6_4_1, case2PortValue6_4_2, case2PortValue6_4_3, case2PortValue6_4_4, case2PortValue6_4_5, case2PortValue6_4_6, case2PortValue6_4_7]
#print axioms case2PortValues6Part4

theorem case2PortKeys6Part4 : case2R6Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_4_0, case2PortKey6_4_1, case2PortKey6_4_2, case2PortKey6_4_3, case2PortKey6_4_4, case2PortKey6_4_5, case2PortKey6_4_6, case2PortKey6_4_7, True.intro⟩
#print axioms case2PortKeys6Part4

theorem case2PortValue6_5_0 : case2RowOk ((6,⟨1,1,2,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry97 case2PortBLookup97 (by decide +kernel)
#print axioms case2PortValue6_5_0

theorem case2PortKey6_5_0 : decide (((6,⟨1,1,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem97)
#print axioms case2PortKey6_5_0

theorem case2PortValue6_5_1 : case2RowOk ((6,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry66 case2PortBLookup66 (by decide +kernel)
#print axioms case2PortValue6_5_1

theorem case2PortKey6_5_1 : decide (((6,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey6_5_1

theorem case2PortValue6_5_2 : case2RowOk ((6,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry73 case2PortBLookup73 (by decide +kernel)
#print axioms case2PortValue6_5_2

theorem case2PortKey6_5_2 : decide (((6,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem73)
#print axioms case2PortKey6_5_2

theorem case2PortValue6_5_3 : case2RowOk ((6,⟨1,1,2,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry83 case2PortBLookup83 (by decide +kernel)
#print axioms case2PortValue6_5_3

theorem case2PortKey6_5_3 : decide (((6,⟨1,1,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem83)
#print axioms case2PortKey6_5_3

theorem case2PortValue6_5_4 : case2RowOk ((6,⟨1,1,2,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry98 case2PortBLookup98 (by decide +kernel)
#print axioms case2PortValue6_5_4

theorem case2PortKey6_5_4 : decide (((6,⟨1,1,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem98)
#print axioms case2PortKey6_5_4

theorem case2PortValue6_5_5 : case2RowOk ((6,⟨1,1,2,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry84 case2PortBLookup84 (by decide +kernel)
#print axioms case2PortValue6_5_5

theorem case2PortKey6_5_5 : decide (((6,⟨1,1,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem84)
#print axioms case2PortKey6_5_5

theorem case2PortValue6_5_6 : case2RowOk ((6,⟨1,1,2,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry99 case2PortBLookup99 (by decide +kernel)
#print axioms case2PortValue6_5_6

theorem case2PortKey6_5_6 : decide (((6,⟨1,1,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem99)
#print axioms case2PortKey6_5_6

theorem case2PortValue6_5_7 : case2RowOk ((6,⟨1,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry74 case2PortBLookup74 (by decide +kernel)
#print axioms case2PortValue6_5_7

theorem case2PortKey6_5_7 : decide (((6,⟨1,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem74)
#print axioms case2PortKey6_5_7

theorem case2PortValues6Part5 : case2R6Part5.all case2RowOk = true := by
  simp only [case2R6Part5, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_5_0, case2PortValue6_5_1, case2PortValue6_5_2, case2PortValue6_5_3, case2PortValue6_5_4, case2PortValue6_5_5, case2PortValue6_5_6, case2PortValue6_5_7]
#print axioms case2PortValues6Part5

theorem case2PortKeys6Part5 : case2R6Part5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_5_0, case2PortKey6_5_1, case2PortKey6_5_2, case2PortKey6_5_3, case2PortKey6_5_4, case2PortKey6_5_5, case2PortKey6_5_6, case2PortKey6_5_7, True.intro⟩
#print axioms case2PortKeys6Part5

theorem case2PortValue6_6_0 : case2RowOk ((6,⟨1,1,3,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry85 case2PortBLookup85 (by decide +kernel)
#print axioms case2PortValue6_6_0

theorem case2PortKey6_6_0 : decide (((6,⟨1,1,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem85)
#print axioms case2PortKey6_6_0

theorem case2PortValue6_6_1 : case2RowOk ((6,⟨1,1,3,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry100 case2PortBLookup100 (by decide +kernel)
#print axioms case2PortValue6_6_1

theorem case2PortKey6_6_1 : decide (((6,⟨1,1,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem100)
#print axioms case2PortKey6_6_1

theorem case2PortValue6_6_2 : case2RowOk ((6,⟨1,1,3,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 6 case2BEntry101 case2PortBLookup101 (by decide +kernel)
#print axioms case2PortValue6_6_2

theorem case2PortKey6_6_2 : decide (((6,⟨1,1,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem101)
#print axioms case2PortKey6_6_2

theorem case2PortValues6Part6 : case2R6Part6.all case2RowOk = true := by
  simp only [case2R6Part6, List.all_cons, List.all_nil, Bool.true_and, case2PortValue6_6_0, case2PortValue6_6_1, case2PortValue6_6_2]
#print axioms case2PortValues6Part6

theorem case2PortKeys6Part6 : case2R6Part6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey6_6_0, case2PortKey6_6_1, case2PortKey6_6_2, True.intro⟩
#print axioms case2PortKeys6Part6

theorem case2PortValues6 : case2R6.all case2RowOk = true := by
  simp only [case2R6, List.all_append, Bool.true_and, case2PortValues6Part0, case2PortValues6Part1, case2PortValues6Part2, case2PortValues6Part3, case2PortValues6Part4, case2PortValues6Part5, case2PortValues6Part6]
#print axioms case2PortValues6

theorem case2PortKeys6 : case2R6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R6, List.all_append, Bool.true_and, case2PortKeys6Part0, case2PortKeys6Part1, case2PortKeys6Part2, case2PortKeys6Part3, case2PortKeys6Part4, case2PortKeys6Part5, case2PortKeys6Part6]
#print axioms case2PortKeys6

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue7_0_0 : case2RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry0 case2PortBLookup0 (by decide +kernel)
#print axioms case2PortValue7_0_0

theorem case2PortKey7_0_0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey7_0_0

theorem case2PortValue7_0_1 : case2RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry1 case2PortBLookup1 (by decide +kernel)
#print axioms case2PortValue7_0_1

theorem case2PortKey7_0_1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey7_0_1

theorem case2PortValue7_0_2 : case2RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry2 case2PortBLookup2 (by decide +kernel)
#print axioms case2PortValue7_0_2

theorem case2PortKey7_0_2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey7_0_2

theorem case2PortValue7_0_3 : case2RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry3 case2PortBLookup3 (by decide +kernel)
#print axioms case2PortValue7_0_3

theorem case2PortKey7_0_3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey7_0_3

theorem case2PortValue7_0_4 : case2RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry4 case2PortBLookup4 (by decide +kernel)
#print axioms case2PortValue7_0_4

theorem case2PortKey7_0_4 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey7_0_4

theorem case2PortValue7_0_5 : case2RowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry5 case2PortBLookup5 (by decide +kernel)
#print axioms case2PortValue7_0_5

theorem case2PortKey7_0_5 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey7_0_5

theorem case2PortValue7_0_6 : case2RowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry6 case2PortBLookup6 (by decide +kernel)
#print axioms case2PortValue7_0_6

theorem case2PortKey7_0_6 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey7_0_6

theorem case2PortValue7_0_7 : case2RowOk ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry7 case2PortBLookup7 (by decide +kernel)
#print axioms case2PortValue7_0_7

theorem case2PortKey7_0_7 : decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem7)
#print axioms case2PortKey7_0_7

theorem case2PortValues7Part0 : case2R7Part0.all case2RowOk = true := by
  simp only [case2R7Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_0_0, case2PortValue7_0_1, case2PortValue7_0_2, case2PortValue7_0_3, case2PortValue7_0_4, case2PortValue7_0_5, case2PortValue7_0_6, case2PortValue7_0_7]
#print axioms case2PortValues7Part0

theorem case2PortKeys7Part0 : case2R7Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_0_0, case2PortKey7_0_1, case2PortKey7_0_2, case2PortKey7_0_3, case2PortKey7_0_4, case2PortKey7_0_5, case2PortKey7_0_6, case2PortKey7_0_7, True.intro⟩
#print axioms case2PortKeys7Part0

theorem case2PortValue7_1_0 : case2RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry9 case2PortBLookup9 (by decide +kernel)
#print axioms case2PortValue7_1_0

theorem case2PortKey7_1_0 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey7_1_0

theorem case2PortValue7_1_1 : case2RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry10 case2PortBLookup10 (by decide +kernel)
#print axioms case2PortValue7_1_1

theorem case2PortKey7_1_1 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey7_1_1

theorem case2PortValue7_1_2 : case2RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry11 case2PortBLookup11 (by decide +kernel)
#print axioms case2PortValue7_1_2

theorem case2PortKey7_1_2 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey7_1_2

theorem case2PortValue7_1_3 : case2RowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry12 case2PortBLookup12 (by decide +kernel)
#print axioms case2PortValue7_1_3

theorem case2PortKey7_1_3 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey7_1_3

theorem case2PortValue7_1_4 : case2RowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry13 case2PortBLookup13 (by decide +kernel)
#print axioms case2PortValue7_1_4

theorem case2PortKey7_1_4 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey7_1_4

theorem case2PortValue7_1_5 : case2RowOk ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry14 case2PortBLookup14 (by decide +kernel)
#print axioms case2PortValue7_1_5

theorem case2PortKey7_1_5 : decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem14)
#print axioms case2PortKey7_1_5

theorem case2PortValue7_1_6 : case2RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry16 case2PortBLookup16 (by decide +kernel)
#print axioms case2PortValue7_1_6

theorem case2PortKey7_1_6 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey7_1_6

theorem case2PortValue7_1_7 : case2RowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry17 case2PortBLookup17 (by decide +kernel)
#print axioms case2PortValue7_1_7

theorem case2PortKey7_1_7 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey7_1_7

theorem case2PortValues7Part1 : case2R7Part1.all case2RowOk = true := by
  simp only [case2R7Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_1_0, case2PortValue7_1_1, case2PortValue7_1_2, case2PortValue7_1_3, case2PortValue7_1_4, case2PortValue7_1_5, case2PortValue7_1_6, case2PortValue7_1_7]
#print axioms case2PortValues7Part1

theorem case2PortKeys7Part1 : case2R7Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_1_0, case2PortKey7_1_1, case2PortKey7_1_2, case2PortKey7_1_3, case2PortKey7_1_4, case2PortKey7_1_5, case2PortKey7_1_6, case2PortKey7_1_7, True.intro⟩
#print axioms case2PortKeys7Part1

theorem case2PortValue7_2_0 : case2RowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry18 case2PortBLookup18 (by decide +kernel)
#print axioms case2PortValue7_2_0

theorem case2PortKey7_2_0 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey7_2_0

theorem case2PortValue7_2_1 : case2RowOk ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry19 case2PortBLookup19 (by decide +kernel)
#print axioms case2PortValue7_2_1

theorem case2PortKey7_2_1 : decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem19)
#print axioms case2PortKey7_2_1

theorem case2PortValue7_2_2 : case2RowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry21 case2PortBLookup21 (by decide +kernel)
#print axioms case2PortValue7_2_2

theorem case2PortKey7_2_2 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey7_2_2

theorem case2PortValue7_2_3 : case2RowOk ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry22 case2PortBLookup22 (by decide +kernel)
#print axioms case2PortValue7_2_3

theorem case2PortKey7_2_3 : decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem22)
#print axioms case2PortKey7_2_3

theorem case2PortValue7_2_4 : case2RowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry25 case2PortBLookup25 (by decide +kernel)
#print axioms case2PortValue7_2_4

theorem case2PortKey7_2_4 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey7_2_4

theorem case2PortValue7_2_5 : case2RowOk ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry26 case2PortBLookup26 (by decide +kernel)
#print axioms case2PortValue7_2_5

theorem case2PortKey7_2_5 : decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey7_2_5

theorem case2PortValue7_2_6 : case2RowOk ((7,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry27 case2PortBLookup27 (by decide +kernel)
#print axioms case2PortValue7_2_6

theorem case2PortKey7_2_6 : decide (((7,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem27)
#print axioms case2PortKey7_2_6

theorem case2PortValue7_2_7 : case2RowOk ((7,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry28 case2PortBLookup28 (by decide +kernel)
#print axioms case2PortValue7_2_7

theorem case2PortKey7_2_7 : decide (((7,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem28)
#print axioms case2PortKey7_2_7

theorem case2PortValues7Part2 : case2R7Part2.all case2RowOk = true := by
  simp only [case2R7Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_2_0, case2PortValue7_2_1, case2PortValue7_2_2, case2PortValue7_2_3, case2PortValue7_2_4, case2PortValue7_2_5, case2PortValue7_2_6, case2PortValue7_2_7]
#print axioms case2PortValues7Part2

theorem case2PortKeys7Part2 : case2R7Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_2_0, case2PortKey7_2_1, case2PortKey7_2_2, case2PortKey7_2_3, case2PortKey7_2_4, case2PortKey7_2_5, case2PortKey7_2_6, case2PortKey7_2_7, True.intro⟩
#print axioms case2PortKeys7Part2

theorem case2PortValue7_3_0 : case2RowOk ((7,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry30 case2PortBLookup30 (by decide +kernel)
#print axioms case2PortValue7_3_0

theorem case2PortKey7_3_0 : decide (((7,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem30)
#print axioms case2PortKey7_3_0

theorem case2PortValue7_3_1 : case2RowOk ((7,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry31 case2PortBLookup31 (by decide +kernel)
#print axioms case2PortValue7_3_1

theorem case2PortKey7_3_1 : decide (((7,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem31)
#print axioms case2PortKey7_3_1

theorem case2PortValue7_3_2 : case2RowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry35 case2PortBLookup35 (by decide +kernel)
#print axioms case2PortValue7_3_2

theorem case2PortKey7_3_2 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey7_3_2

theorem case2PortValue7_3_3 : case2RowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry36 case2PortBLookup36 (by decide +kernel)
#print axioms case2PortValue7_3_3

theorem case2PortKey7_3_3 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey7_3_3

theorem case2PortValue7_3_4 : case2RowOk ((7,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry37 case2PortBLookup37 (by decide +kernel)
#print axioms case2PortValue7_3_4

theorem case2PortKey7_3_4 : decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem37)
#print axioms case2PortKey7_3_4

theorem case2PortValue7_3_5 : case2RowOk ((7,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry38 case2PortBLookup38 (by decide +kernel)
#print axioms case2PortValue7_3_5

theorem case2PortKey7_3_5 : decide (((7,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem38)
#print axioms case2PortKey7_3_5

theorem case2PortValue7_3_6 : case2RowOk ((7,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry41 case2PortBLookup41 (by decide +kernel)
#print axioms case2PortValue7_3_6

theorem case2PortKey7_3_6 : decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem41)
#print axioms case2PortKey7_3_6

theorem case2PortValue7_3_7 : case2RowOk ((7,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry42 case2PortBLookup42 (by decide +kernel)
#print axioms case2PortValue7_3_7

theorem case2PortKey7_3_7 : decide (((7,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem42)
#print axioms case2PortKey7_3_7

theorem case2PortValues7Part3 : case2R7Part3.all case2RowOk = true := by
  simp only [case2R7Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_3_0, case2PortValue7_3_1, case2PortValue7_3_2, case2PortValue7_3_3, case2PortValue7_3_4, case2PortValue7_3_5, case2PortValue7_3_6, case2PortValue7_3_7]
#print axioms case2PortValues7Part3

theorem case2PortKeys7Part3 : case2R7Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_3_0, case2PortKey7_3_1, case2PortKey7_3_2, case2PortKey7_3_3, case2PortKey7_3_4, case2PortKey7_3_5, case2PortKey7_3_6, case2PortKey7_3_7, True.intro⟩
#print axioms case2PortKeys7Part3

theorem case2PortValue7_4_0 : case2RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry51 case2PortBLookup51 (by decide +kernel)
#print axioms case2PortValue7_4_0

theorem case2PortKey7_4_0 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey7_4_0

theorem case2PortValue7_4_1 : case2RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 7 case2BEntry52 case2PortBLookup52 (by decide +kernel)
#print axioms case2PortValue7_4_1

theorem case2PortKey7_4_1 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey7_4_1

theorem case2PortValues7Part4 : case2R7Part4.all case2RowOk = true := by
  simp only [case2R7Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue7_4_0, case2PortValue7_4_1]
#print axioms case2PortValues7Part4

theorem case2PortKeys7Part4 : case2R7Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey7_4_0, case2PortKey7_4_1, True.intro⟩
#print axioms case2PortKeys7Part4

theorem case2PortValues7 : case2R7.all case2RowOk = true := by
  simp only [case2R7, List.all_append, Bool.true_and, case2PortValues7Part0, case2PortValues7Part1, case2PortValues7Part2, case2PortValues7Part3, case2PortValues7Part4]
#print axioms case2PortValues7

theorem case2PortKeys7 : case2R7.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R7, List.all_append, Bool.true_and, case2PortKeys7Part0, case2PortKeys7Part1, case2PortKeys7Part2, case2PortKeys7Part3, case2PortKeys7Part4]
#print axioms case2PortKeys7

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue8_0_0 : case2RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry0 case2PortBLookup0 (by decide +kernel)
#print axioms case2PortValue8_0_0

theorem case2PortKey8_0_0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey8_0_0

theorem case2PortValue8_0_1 : case2RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry1 case2PortBLookup1 (by decide +kernel)
#print axioms case2PortValue8_0_1

theorem case2PortKey8_0_1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey8_0_1

theorem case2PortValue8_0_2 : case2RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry2 case2PortBLookup2 (by decide +kernel)
#print axioms case2PortValue8_0_2

theorem case2PortKey8_0_2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey8_0_2

theorem case2PortValue8_0_3 : case2RowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry3 case2PortBLookup3 (by decide +kernel)
#print axioms case2PortValue8_0_3

theorem case2PortKey8_0_3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey8_0_3

theorem case2PortValue8_0_4 : case2RowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry4 case2PortBLookup4 (by decide +kernel)
#print axioms case2PortValue8_0_4

theorem case2PortKey8_0_4 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey8_0_4

theorem case2PortValue8_0_5 : case2RowOk ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry5 case2PortBLookup5 (by decide +kernel)
#print axioms case2PortValue8_0_5

theorem case2PortKey8_0_5 : decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey8_0_5

theorem case2PortValue8_0_6 : case2RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry9 case2PortBLookup9 (by decide +kernel)
#print axioms case2PortValue8_0_6

theorem case2PortKey8_0_6 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey8_0_6

theorem case2PortValue8_0_7 : case2RowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry10 case2PortBLookup10 (by decide +kernel)
#print axioms case2PortValue8_0_7

theorem case2PortKey8_0_7 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey8_0_7

theorem case2PortValues8Part0 : case2R8Part0.all case2RowOk = true := by
  simp only [case2R8Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue8_0_0, case2PortValue8_0_1, case2PortValue8_0_2, case2PortValue8_0_3, case2PortValue8_0_4, case2PortValue8_0_5, case2PortValue8_0_6, case2PortValue8_0_7]
#print axioms case2PortValues8Part0

theorem case2PortKeys8Part0 : case2R8Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey8_0_0, case2PortKey8_0_1, case2PortKey8_0_2, case2PortKey8_0_3, case2PortKey8_0_4, case2PortKey8_0_5, case2PortKey8_0_6, case2PortKey8_0_7, True.intro⟩
#print axioms case2PortKeys8Part0

theorem case2PortValue8_1_0 : case2RowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry11 case2PortBLookup11 (by decide +kernel)
#print axioms case2PortValue8_1_0

theorem case2PortKey8_1_0 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey8_1_0

theorem case2PortValue8_1_1 : case2RowOk ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry12 case2PortBLookup12 (by decide +kernel)
#print axioms case2PortValue8_1_1

theorem case2PortKey8_1_1 : decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey8_1_1

theorem case2PortValue8_1_2 : case2RowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry16 case2PortBLookup16 (by decide +kernel)
#print axioms case2PortValue8_1_2

theorem case2PortKey8_1_2 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey8_1_2

theorem case2PortValue8_1_3 : case2RowOk ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry17 case2PortBLookup17 (by decide +kernel)
#print axioms case2PortValue8_1_3

theorem case2PortKey8_1_3 : decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey8_1_3

theorem case2PortValue8_1_4 : case2RowOk ((8,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry35 case2PortBLookup35 (by decide +kernel)
#print axioms case2PortValue8_1_4

theorem case2PortKey8_1_4 : decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey8_1_4

theorem case2PortValue8_1_5 : case2RowOk ((8,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry36 case2PortBLookup36 (by decide +kernel)
#print axioms case2PortValue8_1_5

theorem case2PortKey8_1_5 : decide (((8,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey8_1_5

theorem case2PortValue8_1_6 : case2RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry51 case2PortBLookup51 (by decide +kernel)
#print axioms case2PortValue8_1_6

theorem case2PortKey8_1_6 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey8_1_6

theorem case2PortValue8_1_7 : case2RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry52 case2PortBLookup52 (by decide +kernel)
#print axioms case2PortValue8_1_7

theorem case2PortKey8_1_7 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey8_1_7

theorem case2PortValues8Part1 : case2R8Part1.all case2RowOk = true := by
  simp only [case2R8Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue8_1_0, case2PortValue8_1_1, case2PortValue8_1_2, case2PortValue8_1_3, case2PortValue8_1_4, case2PortValue8_1_5, case2PortValue8_1_6, case2PortValue8_1_7]
#print axioms case2PortValues8Part1

theorem case2PortKeys8Part1 : case2R8Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey8_1_0, case2PortKey8_1_1, case2PortKey8_1_2, case2PortKey8_1_3, case2PortKey8_1_4, case2PortKey8_1_5, case2PortKey8_1_6, case2PortKey8_1_7, True.intro⟩
#print axioms case2PortKeys8Part1

theorem case2PortValue8_2_0 : case2RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry53 case2PortBLookup53 (by decide +kernel)
#print axioms case2PortValue8_2_0

theorem case2PortKey8_2_0 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey8_2_0

theorem case2PortValue8_2_1 : case2RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 8 case2BEntry54 case2PortBLookup54 (by decide +kernel)
#print axioms case2PortValue8_2_1

theorem case2PortKey8_2_1 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey8_2_1

theorem case2PortValues8Part2 : case2R8Part2.all case2RowOk = true := by
  simp only [case2R8Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue8_2_0, case2PortValue8_2_1]
#print axioms case2PortValues8Part2

theorem case2PortKeys8Part2 : case2R8Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey8_2_0, case2PortKey8_2_1, True.intro⟩
#print axioms case2PortKeys8Part2

theorem case2PortValues8 : case2R8.all case2RowOk = true := by
  simp only [case2R8, List.all_append, Bool.true_and, case2PortValues8Part0, case2PortValues8Part1, case2PortValues8Part2]
#print axioms case2PortValues8

theorem case2PortKeys8 : case2R8.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8, List.all_append, Bool.true_and, case2PortKeys8Part0, case2PortKeys8Part1, case2PortKeys8Part2]
#print axioms case2PortKeys8

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue9_0_0 : case2RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry0 case2PortBLookup0 (by decide +kernel)
#print axioms case2PortValue9_0_0

theorem case2PortKey9_0_0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey9_0_0

theorem case2PortValue9_0_1 : case2RowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry1 case2PortBLookup1 (by decide +kernel)
#print axioms case2PortValue9_0_1

theorem case2PortKey9_0_1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey9_0_1

theorem case2PortValue9_0_2 : case2RowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry2 case2PortBLookup2 (by decide +kernel)
#print axioms case2PortValue9_0_2

theorem case2PortKey9_0_2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey9_0_2

theorem case2PortValue9_0_3 : case2RowOk ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry3 case2PortBLookup3 (by decide +kernel)
#print axioms case2PortValue9_0_3

theorem case2PortKey9_0_3 : decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey9_0_3

theorem case2PortValue9_0_4 : case2RowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry9 case2PortBLookup9 (by decide +kernel)
#print axioms case2PortValue9_0_4

theorem case2PortKey9_0_4 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey9_0_4

theorem case2PortValue9_0_5 : case2RowOk ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry10 case2PortBLookup10 (by decide +kernel)
#print axioms case2PortValue9_0_5

theorem case2PortKey9_0_5 : decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey9_0_5

theorem case2PortValue9_0_6 : case2RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry51 case2PortBLookup51 (by decide +kernel)
#print axioms case2PortValue9_0_6

theorem case2PortKey9_0_6 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey9_0_6

theorem case2PortValue9_0_7 : case2RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry52 case2PortBLookup52 (by decide +kernel)
#print axioms case2PortValue9_0_7

theorem case2PortKey9_0_7 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey9_0_7

theorem case2PortValues9Part0 : case2R9Part0.all case2RowOk = true := by
  simp only [case2R9Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue9_0_0, case2PortValue9_0_1, case2PortValue9_0_2, case2PortValue9_0_3, case2PortValue9_0_4, case2PortValue9_0_5, case2PortValue9_0_6, case2PortValue9_0_7]
#print axioms case2PortValues9Part0

theorem case2PortKeys9Part0 : case2R9Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R9Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey9_0_0, case2PortKey9_0_1, case2PortKey9_0_2, case2PortKey9_0_3, case2PortKey9_0_4, case2PortKey9_0_5, case2PortKey9_0_6, case2PortKey9_0_7, True.intro⟩
#print axioms case2PortKeys9Part0

theorem case2PortValue9_1_0 : case2RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry53 case2PortBLookup53 (by decide +kernel)
#print axioms case2PortValue9_1_0

theorem case2PortKey9_1_0 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey9_1_0

theorem case2PortValue9_1_1 : case2RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry55 case2PortBLookup55 (by decide +kernel)
#print axioms case2PortValue9_1_1

theorem case2PortKey9_1_1 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey9_1_1

theorem case2PortValue9_1_2 : case2RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry54 case2PortBLookup54 (by decide +kernel)
#print axioms case2PortValue9_1_2

theorem case2PortKey9_1_2 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey9_1_2

theorem case2PortValue9_1_3 : case2RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 9 case2BEntry56 case2PortBLookup56 (by decide +kernel)
#print axioms case2PortValue9_1_3

theorem case2PortKey9_1_3 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey9_1_3

theorem case2PortValues9Part1 : case2R9Part1.all case2RowOk = true := by
  simp only [case2R9Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue9_1_0, case2PortValue9_1_1, case2PortValue9_1_2, case2PortValue9_1_3]
#print axioms case2PortValues9Part1

theorem case2PortKeys9Part1 : case2R9Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R9Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey9_1_0, case2PortKey9_1_1, case2PortKey9_1_2, case2PortKey9_1_3, True.intro⟩
#print axioms case2PortKeys9Part1

theorem case2PortValues9 : case2R9.all case2RowOk = true := by
  simp only [case2R9, List.all_append, Bool.true_and, case2PortValues9Part0, case2PortValues9Part1]
#print axioms case2PortValues9

theorem case2PortKeys9 : case2R9.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R9, List.all_append, Bool.true_and, case2PortKeys9Part0, case2PortKeys9Part1]
#print axioms case2PortKeys9

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue10_0_0 : case2RowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry0 case2PortBLookup0 (by decide +kernel)
#print axioms case2PortValue10_0_0

theorem case2PortKey10_0_0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey10_0_0

theorem case2PortValue10_0_1 : case2RowOk ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry1 case2PortBLookup1 (by decide +kernel)
#print axioms case2PortValue10_0_1

theorem case2PortKey10_0_1 : decide (((10,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey10_0_1

theorem case2PortValue10_0_2 : case2RowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry51 case2PortBLookup51 (by decide +kernel)
#print axioms case2PortValue10_0_2

theorem case2PortKey10_0_2 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey10_0_2

theorem case2PortValue10_0_3 : case2RowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry52 case2PortBLookup52 (by decide +kernel)
#print axioms case2PortValue10_0_3

theorem case2PortKey10_0_3 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey10_0_3

theorem case2PortValue10_0_4 : case2RowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry53 case2PortBLookup53 (by decide +kernel)
#print axioms case2PortValue10_0_4

theorem case2PortKey10_0_4 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey10_0_4

theorem case2PortValue10_0_5 : case2RowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry55 case2PortBLookup55 (by decide +kernel)
#print axioms case2PortValue10_0_5

theorem case2PortKey10_0_5 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey10_0_5

theorem case2PortValue10_0_6 : case2RowOk ((10,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry58 case2PortBLookup58 (by decide +kernel)
#print axioms case2PortValue10_0_6

theorem case2PortKey10_0_6 : decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey10_0_6

theorem case2PortValue10_0_7 : case2RowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry54 case2PortBLookup54 (by decide +kernel)
#print axioms case2PortValue10_0_7

theorem case2PortKey10_0_7 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey10_0_7

theorem case2PortValues10Part0 : case2R10Part0.all case2RowOk = true := by
  simp only [case2R10Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue10_0_0, case2PortValue10_0_1, case2PortValue10_0_2, case2PortValue10_0_3, case2PortValue10_0_4, case2PortValue10_0_5, case2PortValue10_0_6, case2PortValue10_0_7]
#print axioms case2PortValues10Part0

theorem case2PortKeys10Part0 : case2R10Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R10Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey10_0_0, case2PortKey10_0_1, case2PortKey10_0_2, case2PortKey10_0_3, case2PortKey10_0_4, case2PortKey10_0_5, case2PortKey10_0_6, case2PortKey10_0_7, True.intro⟩
#print axioms case2PortKeys10Part0

theorem case2PortValue10_1_0 : case2RowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry56 case2PortBLookup56 (by decide +kernel)
#print axioms case2PortValue10_1_0

theorem case2PortKey10_1_0 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey10_1_0

theorem case2PortValue10_1_1 : case2RowOk ((10,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry59 case2PortBLookup59 (by decide +kernel)
#print axioms case2PortValue10_1_1

theorem case2PortKey10_1_1 : decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey10_1_1

theorem case2PortValue10_1_2 : case2RowOk ((10,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry60 case2PortBLookup60 (by decide +kernel)
#print axioms case2PortValue10_1_2

theorem case2PortKey10_1_2 : decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey10_1_2

theorem case2PortValue10_1_3 : case2RowOk ((10,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 10 case2BEntry57 case2PortBLookup57 (by decide +kernel)
#print axioms case2PortValue10_1_3

theorem case2PortKey10_1_3 : decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey10_1_3

theorem case2PortValues10Part1 : case2R10Part1.all case2RowOk = true := by
  simp only [case2R10Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue10_1_0, case2PortValue10_1_1, case2PortValue10_1_2, case2PortValue10_1_3]
#print axioms case2PortValues10Part1

theorem case2PortKeys10Part1 : case2R10Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R10Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey10_1_0, case2PortKey10_1_1, case2PortKey10_1_2, case2PortKey10_1_3, True.intro⟩
#print axioms case2PortKeys10Part1

theorem case2PortValues10 : case2R10.all case2RowOk = true := by
  simp only [case2R10, List.all_append, Bool.true_and, case2PortValues10Part0, case2PortValues10Part1]
#print axioms case2PortValues10

theorem case2PortKeys10 : case2R10.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R10, List.all_append, Bool.true_and, case2PortKeys10Part0, case2PortKeys10Part1]
#print axioms case2PortKeys10

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue11_0_0 : case2RowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry51 case2PortBLookup51 (by decide +kernel)
#print axioms case2PortValue11_0_0

theorem case2PortKey11_0_0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey11_0_0

theorem case2PortValue11_0_1 : case2RowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry52 case2PortBLookup52 (by decide +kernel)
#print axioms case2PortValue11_0_1

theorem case2PortKey11_0_1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey11_0_1

theorem case2PortValue11_0_2 : case2RowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry53 case2PortBLookup53 (by decide +kernel)
#print axioms case2PortValue11_0_2

theorem case2PortKey11_0_2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey11_0_2

theorem case2PortValue11_0_3 : case2RowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry55 case2PortBLookup55 (by decide +kernel)
#print axioms case2PortValue11_0_3

theorem case2PortKey11_0_3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey11_0_3

theorem case2PortValue11_0_4 : case2RowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry58 case2PortBLookup58 (by decide +kernel)
#print axioms case2PortValue11_0_4

theorem case2PortKey11_0_4 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey11_0_4

theorem case2PortValue11_0_5 : case2RowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry62 case2PortBLookup62 (by decide +kernel)
#print axioms case2PortValue11_0_5

theorem case2PortKey11_0_5 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey11_0_5

theorem case2PortValue11_0_6 : case2RowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry54 case2PortBLookup54 (by decide +kernel)
#print axioms case2PortValue11_0_6

theorem case2PortKey11_0_6 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey11_0_6

theorem case2PortValue11_0_7 : case2RowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry56 case2PortBLookup56 (by decide +kernel)
#print axioms case2PortValue11_0_7

theorem case2PortKey11_0_7 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey11_0_7

theorem case2PortValues11Part0 : case2R11Part0.all case2RowOk = true := by
  simp only [case2R11Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue11_0_0, case2PortValue11_0_1, case2PortValue11_0_2, case2PortValue11_0_3, case2PortValue11_0_4, case2PortValue11_0_5, case2PortValue11_0_6, case2PortValue11_0_7]
#print axioms case2PortValues11Part0

theorem case2PortKeys11Part0 : case2R11Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R11Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey11_0_0, case2PortKey11_0_1, case2PortKey11_0_2, case2PortKey11_0_3, case2PortKey11_0_4, case2PortKey11_0_5, case2PortKey11_0_6, case2PortKey11_0_7, True.intro⟩
#print axioms case2PortKeys11Part0

theorem case2PortValue11_1_0 : case2RowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry59 case2PortBLookup59 (by decide +kernel)
#print axioms case2PortValue11_1_0

theorem case2PortKey11_1_0 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey11_1_0

theorem case2PortValue11_1_1 : case2RowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry63 case2PortBLookup63 (by decide +kernel)
#print axioms case2PortValue11_1_1

theorem case2PortKey11_1_1 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey11_1_1

theorem case2PortValue11_1_2 : case2RowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry60 case2PortBLookup60 (by decide +kernel)
#print axioms case2PortValue11_1_2

theorem case2PortKey11_1_2 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey11_1_2

theorem case2PortValue11_1_3 : case2RowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry64 case2PortBLookup64 (by decide +kernel)
#print axioms case2PortValue11_1_3

theorem case2PortKey11_1_3 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey11_1_3

theorem case2PortValue11_1_4 : case2RowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry57 case2PortBLookup57 (by decide +kernel)
#print axioms case2PortValue11_1_4

theorem case2PortKey11_1_4 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey11_1_4

theorem case2PortValue11_1_5 : case2RowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 11 case2BEntry61 case2PortBLookup61 (by decide +kernel)
#print axioms case2PortValue11_1_5

theorem case2PortKey11_1_5 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey11_1_5

theorem case2PortValues11Part1 : case2R11Part1.all case2RowOk = true := by
  simp only [case2R11Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue11_1_0, case2PortValue11_1_1, case2PortValue11_1_2, case2PortValue11_1_3, case2PortValue11_1_4, case2PortValue11_1_5]
#print axioms case2PortValues11Part1

theorem case2PortKeys11Part1 : case2R11Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R11Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey11_1_0, case2PortKey11_1_1, case2PortKey11_1_2, case2PortKey11_1_3, case2PortKey11_1_4, case2PortKey11_1_5, True.intro⟩
#print axioms case2PortKeys11Part1

theorem case2PortValues11 : case2R11.all case2RowOk = true := by
  simp only [case2R11, List.all_append, Bool.true_and, case2PortValues11Part0, case2PortValues11Part1]
#print axioms case2PortValues11

theorem case2PortKeys11 : case2R11.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R11, List.all_append, Bool.true_and, case2PortKeys11Part0, case2PortKeys11Part1]
#print axioms case2PortKeys11

end Conjectures.Erdos.P931.FourThree
