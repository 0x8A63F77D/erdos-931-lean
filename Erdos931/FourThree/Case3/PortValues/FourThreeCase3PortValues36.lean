module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue36_0_0 : case3RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue36_0_0

theorem case3PortKey36_0_0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey36_0_0

theorem case3PortValue36_0_1 : case3RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue36_0_1

theorem case3PortKey36_0_1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey36_0_1

theorem case3PortValue36_0_2 : case3RowOk ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue36_0_2

theorem case3PortKey36_0_2 : decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey36_0_2

theorem case3PortValue36_0_3 : case3RowOk ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue36_0_3

theorem case3PortKey36_0_3 : decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey36_0_3

theorem case3PortValue36_0_4 : case3RowOk ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue36_0_4

theorem case3PortKey36_0_4 : decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey36_0_4

theorem case3PortValue36_0_5 : case3RowOk ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue36_0_5

theorem case3PortKey36_0_5 : decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey36_0_5

theorem case3PortValue36_0_6 : case3RowOk ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue36_0_6

theorem case3PortKey36_0_6 : decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey36_0_6

theorem case3PortValue36_0_7 : case3RowOk ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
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

theorem case3PortValue36_1_0 : case3RowOk ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 36) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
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

theorem case3PortValue37_0_0 : case3RowOk ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 37) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue37_0_0

theorem case3PortKey37_0_0 : decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey37_0_0

theorem case3PortValue37_0_1 : case3RowOk ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 37) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue37_0_1

theorem case3PortKey37_0_1 : decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey37_0_1

theorem case3PortValue37_0_2 : case3RowOk ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 37) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue37_0_2

theorem case3PortKey37_0_2 : decide (((37,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey37_0_2

theorem case3PortValue37_0_3 : case3RowOk ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 37) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue37_0_3

theorem case3PortKey37_0_3 : decide (((37,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey37_0_3

theorem case3PortValue37_0_4 : case3RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 37) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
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

theorem case3PortValue38_0_0 : case3RowOk ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 38) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue38_0_0

theorem case3PortKey38_0_0 : decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey38_0_0

theorem case3PortValue38_0_1 : case3RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 38) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue38_0_1

theorem case3PortKey38_0_1 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey38_0_1

theorem case3PortValue38_0_2 : case3RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 38) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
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

theorem case3PortValue39_0_0 : case3RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 39) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue39_0_0

theorem case3PortKey39_0_0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey39_0_0

theorem case3PortValue39_0_1 : case3RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 39) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue39_0_1

theorem case3PortKey39_0_1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey39_0_1

theorem case3PortValue39_0_2 : case3RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 39) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue39_0_2

theorem case3PortKey39_0_2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey39_0_2

theorem case3PortValue39_0_3 : case3RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 39) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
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

theorem case3PortValue40_0_0 : case3RowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 40) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue40_0_0

theorem case3PortKey40_0_0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey40_0_0

theorem case3PortValue40_0_1 : case3RowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 40) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue40_0_1

theorem case3PortKey40_0_1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey40_0_1

theorem case3PortValue40_0_2 : case3RowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 40) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue40_0_2

theorem case3PortKey40_0_2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey40_0_2

theorem case3PortValue40_0_3 : case3RowOk ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 40) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue40_0_3

theorem case3PortKey40_0_3 : decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey40_0_3

theorem case3PortValue40_0_4 : case3RowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 40) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue40_0_4

theorem case3PortKey40_0_4 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey40_0_4

theorem case3PortValue40_0_5 : case3RowOk ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 40) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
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

theorem case3PortValue41_0_0 : case3RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue41_0_0

theorem case3PortKey41_0_0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey41_0_0

theorem case3PortValue41_0_1 : case3RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue41_0_1

theorem case3PortKey41_0_1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey41_0_1

theorem case3PortValue41_0_2 : case3RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue41_0_2

theorem case3PortKey41_0_2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey41_0_2

theorem case3PortValue41_0_3 : case3RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue41_0_3

theorem case3PortKey41_0_3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey41_0_3

theorem case3PortValue41_0_4 : case3RowOk ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue41_0_4

theorem case3PortKey41_0_4 : decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey41_0_4

theorem case3PortValue41_0_5 : case3RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue41_0_5

theorem case3PortKey41_0_5 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey41_0_5

theorem case3PortValue41_0_6 : case3RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue41_0_6

theorem case3PortKey41_0_6 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey41_0_6

theorem case3PortValue41_0_7 : case3RowOk ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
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

theorem case3PortValue41_1_0 : case3RowOk ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 41) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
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
