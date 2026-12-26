module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue5_0_0 : case3RowOk ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue5_0_0

theorem case3PortKey5_0_0 : decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey5_0_0

theorem case3PortValue5_0_1 : case3RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue5_0_1

theorem case3PortKey5_0_1 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey5_0_1

theorem case3PortValue5_0_2 : case3RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue5_0_2

theorem case3PortKey5_0_2 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey5_0_2

theorem case3PortValue5_0_3 : case3RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue5_0_3

theorem case3PortKey5_0_3 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey5_0_3

theorem case3PortValue5_0_4 : case3RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue5_0_4

theorem case3PortKey5_0_4 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey5_0_4

theorem case3PortValue5_0_5 : case3RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue5_0_5

theorem case3PortKey5_0_5 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey5_0_5

theorem case3PortValue5_0_6 : case3RowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue5_0_6

theorem case3PortKey5_0_6 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey5_0_6

theorem case3PortValue5_0_7 : case3RowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry83.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup83]
  decide +kernel
#print axioms case3PortValue5_0_7

theorem case3PortKey5_0_7 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey5_0_7

theorem case3PortValues5Part0 : case3R5Part0.all case3RowOk = true := by
  simp only [case3R5Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_0_0, case3PortValue5_0_1, case3PortValue5_0_2, case3PortValue5_0_3, case3PortValue5_0_4, case3PortValue5_0_5, case3PortValue5_0_6, case3PortValue5_0_7]
#print axioms case3PortValues5Part0

theorem case3PortKeys5Part0 : case3R5Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_0_0, case3PortKey5_0_1, case3PortKey5_0_2, case3PortKey5_0_3, case3PortKey5_0_4, case3PortKey5_0_5, case3PortKey5_0_6, case3PortKey5_0_7, True.intro⟩
#print axioms case3PortKeys5Part0

theorem case3PortValue5_1_0 : case3RowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry89.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup89]
  decide +kernel
#print axioms case3PortValue5_1_0

theorem case3PortKey5_1_0 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey5_1_0

theorem case3PortValue5_1_1 : case3RowOk ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry95.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup95]
  decide +kernel
#print axioms case3PortValue5_1_1

theorem case3PortKey5_1_1 : decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey5_1_1

theorem case3PortValue5_1_2 : case3RowOk ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry106.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup106]
  decide +kernel
#print axioms case3PortValue5_1_2

theorem case3PortKey5_1_2 : decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem106)
#print axioms case3PortKey5_1_2

theorem case3PortValue5_1_3 : case3RowOk ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry119.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup119]
  decide +kernel
#print axioms case3PortValue5_1_3

theorem case3PortKey5_1_3 : decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem119)
#print axioms case3PortKey5_1_3

theorem case3PortValue5_1_4 : case3RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue5_1_4

theorem case3PortKey5_1_4 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey5_1_4

theorem case3PortValue5_1_5 : case3RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue5_1_5

theorem case3PortKey5_1_5 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey5_1_5

theorem case3PortValue5_1_6 : case3RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue5_1_6

theorem case3PortKey5_1_6 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey5_1_6

theorem case3PortValue5_1_7 : case3RowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue5_1_7

theorem case3PortKey5_1_7 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey5_1_7

theorem case3PortValues5Part1 : case3R5Part1.all case3RowOk = true := by
  simp only [case3R5Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_1_0, case3PortValue5_1_1, case3PortValue5_1_2, case3PortValue5_1_3, case3PortValue5_1_4, case3PortValue5_1_5, case3PortValue5_1_6, case3PortValue5_1_7]
#print axioms case3PortValues5Part1

theorem case3PortKeys5Part1 : case3R5Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_1_0, case3PortKey5_1_1, case3PortKey5_1_2, case3PortKey5_1_3, case3PortKey5_1_4, case3PortKey5_1_5, case3PortKey5_1_6, case3PortKey5_1_7, True.intro⟩
#print axioms case3PortKeys5Part1

theorem case3PortValue5_2_0 : case3RowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry84.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup84]
  decide +kernel
#print axioms case3PortValue5_2_0

theorem case3PortKey5_2_0 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey5_2_0

theorem case3PortValue5_2_1 : case3RowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry90.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup90]
  decide +kernel
#print axioms case3PortValue5_2_1

theorem case3PortKey5_2_1 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey5_2_1

theorem case3PortValue5_2_2 : case3RowOk ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry96.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup96]
  decide +kernel
#print axioms case3PortValue5_2_2

theorem case3PortKey5_2_2 : decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey5_2_2

theorem case3PortValue5_2_3 : case3RowOk ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry107.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup107]
  decide +kernel
#print axioms case3PortValue5_2_3

theorem case3PortKey5_2_3 : decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem107)
#print axioms case3PortKey5_2_3

theorem case3PortValue5_2_4 : case3RowOk ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry120.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup120]
  decide +kernel
#print axioms case3PortValue5_2_4

theorem case3PortKey5_2_4 : decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem120)
#print axioms case3PortKey5_2_4

theorem case3PortValue5_2_5 : case3RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue5_2_5

theorem case3PortKey5_2_5 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey5_2_5

theorem case3PortValue5_2_6 : case3RowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue5_2_6

theorem case3PortKey5_2_6 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey5_2_6

theorem case3PortValue5_2_7 : case3RowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry85.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup85]
  decide +kernel
#print axioms case3PortValue5_2_7

theorem case3PortKey5_2_7 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey5_2_7

theorem case3PortValues5Part2 : case3R5Part2.all case3RowOk = true := by
  simp only [case3R5Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_2_0, case3PortValue5_2_1, case3PortValue5_2_2, case3PortValue5_2_3, case3PortValue5_2_4, case3PortValue5_2_5, case3PortValue5_2_6, case3PortValue5_2_7]
#print axioms case3PortValues5Part2

theorem case3PortKeys5Part2 : case3R5Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_2_0, case3PortKey5_2_1, case3PortKey5_2_2, case3PortKey5_2_3, case3PortKey5_2_4, case3PortKey5_2_5, case3PortKey5_2_6, case3PortKey5_2_7, True.intro⟩
#print axioms case3PortKeys5Part2

theorem case3PortValue5_3_0 : case3RowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry91.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup91]
  decide +kernel
#print axioms case3PortValue5_3_0

theorem case3PortKey5_3_0 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey5_3_0

theorem case3PortValue5_3_1 : case3RowOk ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry97.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup97]
  decide +kernel
#print axioms case3PortValue5_3_1

theorem case3PortKey5_3_1 : decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey5_3_1

theorem case3PortValue5_3_2 : case3RowOk ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry108.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup108]
  decide +kernel
#print axioms case3PortValue5_3_2

theorem case3PortKey5_3_2 : decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem108)
#print axioms case3PortKey5_3_2

theorem case3PortValue5_3_3 : case3RowOk ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry121.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup121]
  decide +kernel
#print axioms case3PortValue5_3_3

theorem case3PortKey5_3_3 : decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem121)
#print axioms case3PortKey5_3_3

theorem case3PortValue5_3_4 : case3RowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry86.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup86]
  decide +kernel
#print axioms case3PortValue5_3_4

theorem case3PortKey5_3_4 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey5_3_4

theorem case3PortValue5_3_5 : case3RowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry92.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup92]
  decide +kernel
#print axioms case3PortValue5_3_5

theorem case3PortKey5_3_5 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey5_3_5

theorem case3PortValue5_3_6 : case3RowOk ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry98.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup98]
  decide +kernel
#print axioms case3PortValue5_3_6

theorem case3PortKey5_3_6 : decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey5_3_6

theorem case3PortValue5_3_7 : case3RowOk ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry109.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup109]
  decide +kernel
#print axioms case3PortValue5_3_7

theorem case3PortKey5_3_7 : decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem109)
#print axioms case3PortKey5_3_7

theorem case3PortValues5Part3 : case3R5Part3.all case3RowOk = true := by
  simp only [case3R5Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_3_0, case3PortValue5_3_1, case3PortValue5_3_2, case3PortValue5_3_3, case3PortValue5_3_4, case3PortValue5_3_5, case3PortValue5_3_6, case3PortValue5_3_7]
#print axioms case3PortValues5Part3

theorem case3PortKeys5Part3 : case3R5Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_3_0, case3PortKey5_3_1, case3PortKey5_3_2, case3PortKey5_3_3, case3PortKey5_3_4, case3PortKey5_3_5, case3PortKey5_3_6, case3PortKey5_3_7, True.intro⟩
#print axioms case3PortKeys5Part3

theorem case3PortValue5_4_0 : case3RowOk ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry122.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup122]
  decide +kernel
#print axioms case3PortValue5_4_0

theorem case3PortKey5_4_0 : decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem122)
#print axioms case3PortKey5_4_0

theorem case3PortValue5_4_1 : case3RowOk ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry99.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup99]
  decide +kernel
#print axioms case3PortValue5_4_1

theorem case3PortKey5_4_1 : decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey5_4_1

theorem case3PortValue5_4_2 : case3RowOk ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry110.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup110]
  decide +kernel
#print axioms case3PortValue5_4_2

theorem case3PortKey5_4_2 : decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem110)
#print axioms case3PortKey5_4_2

theorem case3PortValue5_4_3 : case3RowOk ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry123.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup123]
  decide +kernel
#print axioms case3PortValue5_4_3

theorem case3PortKey5_4_3 : decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem123)
#print axioms case3PortKey5_4_3

theorem case3PortValue5_4_4 : case3RowOk ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry124.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup124]
  decide +kernel
#print axioms case3PortValue5_4_4

theorem case3PortKey5_4_4 : decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem124)
#print axioms case3PortKey5_4_4

theorem case3PortValue5_4_5 : case3RowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue5_4_5

theorem case3PortKey5_4_5 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey5_4_5

theorem case3PortValue5_4_6 : case3RowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry101.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup101]
  decide +kernel
#print axioms case3PortValue5_4_6

theorem case3PortKey5_4_6 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey5_4_6

theorem case3PortValue5_4_7 : case3RowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry111.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup111]
  decide +kernel
#print axioms case3PortValue5_4_7

theorem case3PortKey5_4_7 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey5_4_7

theorem case3PortValues5Part4 : case3R5Part4.all case3RowOk = true := by
  simp only [case3R5Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_4_0, case3PortValue5_4_1, case3PortValue5_4_2, case3PortValue5_4_3, case3PortValue5_4_4, case3PortValue5_4_5, case3PortValue5_4_6, case3PortValue5_4_7]
#print axioms case3PortValues5Part4

theorem case3PortKeys5Part4 : case3R5Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_4_0, case3PortKey5_4_1, case3PortKey5_4_2, case3PortKey5_4_3, case3PortKey5_4_4, case3PortKey5_4_5, case3PortKey5_4_6, case3PortKey5_4_7, True.intro⟩
#print axioms case3PortKeys5Part4

theorem case3PortValue5_5_0 : case3RowOk ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry112.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup112]
  decide +kernel
#print axioms case3PortValue5_5_0

theorem case3PortKey5_5_0 : decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey5_5_0

theorem case3PortValue5_5_1 : case3RowOk ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry125.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup125]
  decide +kernel
#print axioms case3PortValue5_5_1

theorem case3PortKey5_5_1 : decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem125)
#print axioms case3PortKey5_5_1

theorem case3PortValue5_5_2 : case3RowOk ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry126.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup126]
  decide +kernel
#print axioms case3PortValue5_5_2

theorem case3PortKey5_5_2 : decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem126)
#print axioms case3PortKey5_5_2

theorem case3PortValue5_5_3 : case3RowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry113.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup113]
  decide +kernel
#print axioms case3PortValue5_5_3

theorem case3PortKey5_5_3 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey5_5_3

theorem case3PortValue5_5_4 : case3RowOk ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry114.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup114]
  decide +kernel
#print axioms case3PortValue5_5_4

theorem case3PortKey5_5_4 : decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey5_5_4

theorem case3PortValue5_5_5 : case3RowOk ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry127.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup127]
  decide +kernel
#print axioms case3PortValue5_5_5

theorem case3PortKey5_5_5 : decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem127)
#print axioms case3PortKey5_5_5

theorem case3PortValue5_5_6 : case3RowOk ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry128.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup128]
  decide +kernel
#print axioms case3PortValue5_5_6

theorem case3PortKey5_5_6 : decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem128)
#print axioms case3PortKey5_5_6

theorem case3PortValue5_5_7 : case3RowOk ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry129.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup129]
  decide +kernel
#print axioms case3PortValue5_5_7

theorem case3PortKey5_5_7 : decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem129)
#print axioms case3PortKey5_5_7

theorem case3PortValues5Part5 : case3R5Part5.all case3RowOk = true := by
  simp only [case3R5Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_5_0, case3PortValue5_5_1, case3PortValue5_5_2, case3PortValue5_5_3, case3PortValue5_5_4, case3PortValue5_5_5, case3PortValue5_5_6, case3PortValue5_5_7]
#print axioms case3PortValues5Part5

theorem case3PortKeys5Part5 : case3R5Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_5_0, case3PortKey5_5_1, case3PortKey5_5_2, case3PortKey5_5_3, case3PortKey5_5_4, case3PortKey5_5_5, case3PortKey5_5_6, case3PortKey5_5_7, True.intro⟩
#print axioms case3PortKeys5Part5

theorem case3PortValue5_6_0 : case3RowOk ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry130.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup130]
  decide +kernel
#print axioms case3PortValue5_6_0

theorem case3PortKey5_6_0 : decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem130)
#print axioms case3PortKey5_6_0

theorem case3PortValue5_6_1 : case3RowOk ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry131.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup131]
  decide +kernel
#print axioms case3PortValue5_6_1

theorem case3PortKey5_6_1 : decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem131)
#print axioms case3PortKey5_6_1

theorem case3PortValue5_6_2 : case3RowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry81.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup81]
  decide +kernel
#print axioms case3PortValue5_6_2

theorem case3PortKey5_6_2 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey5_6_2

theorem case3PortValue5_6_3 : case3RowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry82.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup82]
  decide +kernel
#print axioms case3PortValue5_6_3

theorem case3PortKey5_6_3 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey5_6_3

theorem case3PortValue5_6_4 : case3RowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry87.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup87]
  decide +kernel
#print axioms case3PortValue5_6_4

theorem case3PortKey5_6_4 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey5_6_4

theorem case3PortValue5_6_5 : case3RowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry93.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup93]
  decide +kernel
#print axioms case3PortValue5_6_5

theorem case3PortKey5_6_5 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey5_6_5

theorem case3PortValue5_6_6 : case3RowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry102.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup102]
  decide +kernel
#print axioms case3PortValue5_6_6

theorem case3PortKey5_6_6 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey5_6_6

theorem case3PortValue5_6_7 : case3RowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry115.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup115]
  decide +kernel
#print axioms case3PortValue5_6_7

theorem case3PortKey5_6_7 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem115)
#print axioms case3PortKey5_6_7

theorem case3PortValues5Part6 : case3R5Part6.all case3RowOk = true := by
  simp only [case3R5Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_6_0, case3PortValue5_6_1, case3PortValue5_6_2, case3PortValue5_6_3, case3PortValue5_6_4, case3PortValue5_6_5, case3PortValue5_6_6, case3PortValue5_6_7]
#print axioms case3PortValues5Part6

theorem case3PortKeys5Part6 : case3R5Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_6_0, case3PortKey5_6_1, case3PortKey5_6_2, case3PortKey5_6_3, case3PortKey5_6_4, case3PortKey5_6_5, case3PortKey5_6_6, case3PortKey5_6_7, True.intro⟩
#print axioms case3PortKeys5Part6

theorem case3PortValue5_7_0 : case3RowOk ((5,⟨1,1,2,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry132.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup132]
  decide +kernel
#print axioms case3PortValue5_7_0

theorem case3PortKey5_7_0 : decide (((5,⟨1,1,2,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem132)
#print axioms case3PortKey5_7_0

theorem case3PortValue5_7_1 : case3RowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry88.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup88]
  decide +kernel
#print axioms case3PortValue5_7_1

theorem case3PortKey5_7_1 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey5_7_1

theorem case3PortValue5_7_2 : case3RowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry94.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup94]
  decide +kernel
#print axioms case3PortValue5_7_2

theorem case3PortKey5_7_2 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey5_7_2

theorem case3PortValue5_7_3 : case3RowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry103.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup103]
  decide +kernel
#print axioms case3PortValue5_7_3

theorem case3PortKey5_7_3 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey5_7_3

theorem case3PortValue5_7_4 : case3RowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry116.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup116]
  decide +kernel
#print axioms case3PortValue5_7_4

theorem case3PortKey5_7_4 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem116)
#print axioms case3PortKey5_7_4

theorem case3PortValue5_7_5 : case3RowOk ((5,⟨1,1,2,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry133.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup133]
  decide +kernel
#print axioms case3PortValue5_7_5

theorem case3PortKey5_7_5 : decide (((5,⟨1,1,2,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem133)
#print axioms case3PortKey5_7_5

theorem case3PortValue5_7_6 : case3RowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry104.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup104]
  decide +kernel
#print axioms case3PortValue5_7_6

theorem case3PortKey5_7_6 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey5_7_6

theorem case3PortValue5_7_7 : case3RowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry117.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup117]
  decide +kernel
#print axioms case3PortValue5_7_7

theorem case3PortKey5_7_7 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem117)
#print axioms case3PortKey5_7_7

theorem case3PortValues5Part7 : case3R5Part7.all case3RowOk = true := by
  simp only [case3R5Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_7_0, case3PortValue5_7_1, case3PortValue5_7_2, case3PortValue5_7_3, case3PortValue5_7_4, case3PortValue5_7_5, case3PortValue5_7_6, case3PortValue5_7_7]
#print axioms case3PortValues5Part7

theorem case3PortKeys5Part7 : case3R5Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_7_0, case3PortKey5_7_1, case3PortKey5_7_2, case3PortKey5_7_3, case3PortKey5_7_4, case3PortKey5_7_5, case3PortKey5_7_6, case3PortKey5_7_7, True.intro⟩
#print axioms case3PortKeys5Part7

theorem case3PortValue5_8_0 : case3RowOk ((5,⟨1,1,2,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry134.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup134]
  decide +kernel
#print axioms case3PortValue5_8_0

theorem case3PortKey5_8_0 : decide (((5,⟨1,1,2,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem134)
#print axioms case3PortKey5_8_0

theorem case3PortValue5_8_1 : case3RowOk ((5,⟨1,1,2,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry135.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup135]
  decide +kernel
#print axioms case3PortValue5_8_1

theorem case3PortKey5_8_1 : decide (((5,⟨1,1,2,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem135)
#print axioms case3PortKey5_8_1

theorem case3PortValue5_8_2 : case3RowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry105.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup105]
  decide +kernel
#print axioms case3PortValue5_8_2

theorem case3PortKey5_8_2 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey5_8_2

theorem case3PortValue5_8_3 : case3RowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry118.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup118]
  decide +kernel
#print axioms case3PortValue5_8_3

theorem case3PortKey5_8_3 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem118)
#print axioms case3PortKey5_8_3

theorem case3PortValue5_8_4 : case3RowOk ((5,⟨1,1,3,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry136.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup136]
  decide +kernel
#print axioms case3PortValue5_8_4

theorem case3PortKey5_8_4 : decide (((5,⟨1,1,3,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem136)
#print axioms case3PortKey5_8_4

theorem case3PortValue5_8_5 : case3RowOk ((5,⟨1,1,3,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry137.1)
    (case3LookupBlock case3BlockCache 5) = 0) = true
  rw [case3PortBLookup137]
  decide +kernel
#print axioms case3PortValue5_8_5

theorem case3PortKey5_8_5 : decide (((5,⟨1,1,3,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem137)
#print axioms case3PortKey5_8_5

theorem case3PortValues5Part8 : case3R5Part8.all case3RowOk = true := by
  simp only [case3R5Part8, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_8_0, case3PortValue5_8_1, case3PortValue5_8_2, case3PortValue5_8_3, case3PortValue5_8_4, case3PortValue5_8_5]
#print axioms case3PortValues5Part8

theorem case3PortKeys5Part8 : case3R5Part8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_8_0, case3PortKey5_8_1, case3PortKey5_8_2, case3PortKey5_8_3, case3PortKey5_8_4, case3PortKey5_8_5, True.intro⟩
#print axioms case3PortKeys5Part8

theorem case3PortValues5 : case3R5.all case3RowOk = true := by
  simp only [case3R5, List.all_append, Bool.true_and, case3PortValues5Part0, case3PortValues5Part1, case3PortValues5Part2, case3PortValues5Part3, case3PortValues5Part4, case3PortValues5Part5, case3PortValues5Part6, case3PortValues5Part7, case3PortValues5Part8]
#print axioms case3PortValues5

theorem case3PortKeys5 : case3R5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5, List.all_append, Bool.true_and, case3PortKeys5Part0, case3PortKeys5Part1, case3PortKeys5Part2, case3PortKeys5Part3, case3PortKeys5Part4, case3PortKeys5Part5, case3PortKeys5Part6, case3PortKeys5Part7, case3PortKeys5Part8]
#print axioms case3PortKeys5

end Conjectures.Erdos.P931.FourThree
