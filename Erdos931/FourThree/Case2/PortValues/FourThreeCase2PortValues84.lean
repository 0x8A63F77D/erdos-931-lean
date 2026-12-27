module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue84_0_0 : case2RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue84_0_0

theorem case2PortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey84_0_0

theorem case2PortValue84_0_1 : case2RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue84_0_1

theorem case2PortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey84_0_1

theorem case2PortValue84_0_2 : case2RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue84_0_2

theorem case2PortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey84_0_2

theorem case2PortValue84_0_3 : case2RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue84_0_3

theorem case2PortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey84_0_3

theorem case2PortValue84_0_4 : case2RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue84_0_4

theorem case2PortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey84_0_4

theorem case2PortValue84_0_5 : case2RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry107.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup107]
  decide +kernel
#print axioms case2PortValue84_0_5

theorem case2PortKey84_0_5 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey84_0_5

theorem case2PortValue84_0_6 : case2RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue84_0_6

theorem case2PortKey84_0_6 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey84_0_6

theorem case2PortValue84_0_7 : case2RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue84_0_7

theorem case2PortKey84_0_7 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey84_0_7

theorem case2PortValues84Part0 : case2R84Part0.all case2RowOk = true := by
  simp only [case2R84Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue84_0_0, case2PortValue84_0_1, case2PortValue84_0_2, case2PortValue84_0_3, case2PortValue84_0_4, case2PortValue84_0_5, case2PortValue84_0_6, case2PortValue84_0_7]
#print axioms case2PortValues84Part0

theorem case2PortKeys84Part0 : case2R84Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R84Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey84_0_0, case2PortKey84_0_1, case2PortKey84_0_2, case2PortKey84_0_3, case2PortKey84_0_4, case2PortKey84_0_5, case2PortKey84_0_6, case2PortKey84_0_7, True.intro⟩
#print axioms case2PortKeys84Part0

theorem case2PortValue84_1_0 : case2RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue84_1_0

theorem case2PortKey84_1_0 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey84_1_0

theorem case2PortValue84_1_1 : case2RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry114.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup114]
  decide +kernel
#print axioms case2PortValue84_1_1

theorem case2PortKey84_1_1 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey84_1_1

theorem case2PortValue84_1_2 : case2RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue84_1_2

theorem case2PortKey84_1_2 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey84_1_2

theorem case2PortValue84_1_3 : case2RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry119.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup119]
  decide +kernel
#print axioms case2PortValue84_1_3

theorem case2PortKey84_1_3 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey84_1_3

theorem case2PortValue84_1_4 : case2RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry127.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup127]
  decide +kernel
#print axioms case2PortValue84_1_4

theorem case2PortKey84_1_4 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey84_1_4

theorem case2PortValue84_1_5 : case2RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry128.1)
    (case2LookupBlock case2BlockCache 84) = 0) = true
  rw [case2PortBLookup128]
  decide +kernel
#print axioms case2PortValue84_1_5

theorem case2PortKey84_1_5 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey84_1_5

theorem case2PortValues84Part1 : case2R84Part1.all case2RowOk = true := by
  simp only [case2R84Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue84_1_0, case2PortValue84_1_1, case2PortValue84_1_2, case2PortValue84_1_3, case2PortValue84_1_4, case2PortValue84_1_5]
#print axioms case2PortValues84Part1

theorem case2PortKeys84Part1 : case2R84Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R84Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey84_1_0, case2PortKey84_1_1, case2PortKey84_1_2, case2PortKey84_1_3, case2PortKey84_1_4, case2PortKey84_1_5, True.intro⟩
#print axioms case2PortKeys84Part1

theorem case2PortValues84 : case2R84.all case2RowOk = true := by
  simp only [case2R84, List.all_append, Bool.true_and, case2PortValues84Part0, case2PortValues84Part1]
#print axioms case2PortValues84

theorem case2PortKeys84 : case2R84.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R84, List.all_append, Bool.true_and, case2PortKeys84Part0, case2PortKeys84Part1]
#print axioms case2PortKeys84

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue85_0_0 : case2RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue85_0_0

theorem case2PortKey85_0_0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey85_0_0

theorem case2PortValue85_0_1 : case2RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue85_0_1

theorem case2PortKey85_0_1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey85_0_1

theorem case2PortValue85_0_2 : case2RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue85_0_2

theorem case2PortKey85_0_2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey85_0_2

theorem case2PortValue85_0_3 : case2RowOk ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue85_0_3

theorem case2PortKey85_0_3 : decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey85_0_3

theorem case2PortValue85_0_4 : case2RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue85_0_4

theorem case2PortKey85_0_4 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey85_0_4

theorem case2PortValue85_0_5 : case2RowOk ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue85_0_5

theorem case2PortKey85_0_5 : decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey85_0_5

theorem case2PortValue85_0_6 : case2RowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 85) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue85_0_6

theorem case2PortKey85_0_6 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey85_0_6

theorem case2PortValues85Part0 : case2R85Part0.all case2RowOk = true := by
  simp only [case2R85Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue85_0_0, case2PortValue85_0_1, case2PortValue85_0_2, case2PortValue85_0_3, case2PortValue85_0_4, case2PortValue85_0_5, case2PortValue85_0_6]
#print axioms case2PortValues85Part0

theorem case2PortKeys85Part0 : case2R85Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R85Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey85_0_0, case2PortKey85_0_1, case2PortKey85_0_2, case2PortKey85_0_3, case2PortKey85_0_4, case2PortKey85_0_5, case2PortKey85_0_6, True.intro⟩
#print axioms case2PortKeys85Part0

theorem case2PortValues85 : case2R85.all case2RowOk = true := case2PortValues85Part0
#print axioms case2PortValues85

theorem case2PortKeys85 : case2R85.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys85Part0
#print axioms case2PortKeys85

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue86_0_0 : case2RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue86_0_0

theorem case2PortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey86_0_0

theorem case2PortValue86_0_1 : case2RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue86_0_1

theorem case2PortKey86_0_1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey86_0_1

theorem case2PortValue86_0_2 : case2RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue86_0_2

theorem case2PortKey86_0_2 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey86_0_2

theorem case2PortValue86_0_3 : case2RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 86) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue86_0_3

theorem case2PortKey86_0_3 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey86_0_3

theorem case2PortValues86Part0 : case2R86Part0.all case2RowOk = true := by
  simp only [case2R86Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue86_0_0, case2PortValue86_0_1, case2PortValue86_0_2, case2PortValue86_0_3]
#print axioms case2PortValues86Part0

theorem case2PortKeys86Part0 : case2R86Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R86Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey86_0_0, case2PortKey86_0_1, case2PortKey86_0_2, case2PortKey86_0_3, True.intro⟩
#print axioms case2PortKeys86Part0

theorem case2PortValues86 : case2R86.all case2RowOk = true := case2PortValues86Part0
#print axioms case2PortValues86

theorem case2PortKeys86 : case2R86.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys86Part0
#print axioms case2PortKeys86

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue87_0_0 : case2RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 87) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue87_0_0

theorem case2PortKey87_0_0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey87_0_0

theorem case2PortValue87_0_1 : case2RowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 87) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue87_0_1

theorem case2PortKey87_0_1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey87_0_1

theorem case2PortValue87_0_2 : case2RowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 87) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue87_0_2

theorem case2PortKey87_0_2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey87_0_2

theorem case2PortValue87_0_3 : case2RowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 87) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue87_0_3

theorem case2PortKey87_0_3 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey87_0_3

theorem case2PortValues87Part0 : case2R87Part0.all case2RowOk = true := by
  simp only [case2R87Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue87_0_0, case2PortValue87_0_1, case2PortValue87_0_2, case2PortValue87_0_3]
#print axioms case2PortValues87Part0

theorem case2PortKeys87Part0 : case2R87Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R87Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey87_0_0, case2PortKey87_0_1, case2PortKey87_0_2, case2PortKey87_0_3, True.intro⟩
#print axioms case2PortKeys87Part0

theorem case2PortValues87 : case2R87.all case2RowOk = true := case2PortValues87Part0
#print axioms case2PortValues87

theorem case2PortKeys87 : case2R87.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys87Part0
#print axioms case2PortKeys87

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue88_0_0 : case2RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 88) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue88_0_0

theorem case2PortKey88_0_0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey88_0_0

theorem case2PortValue88_0_1 : case2RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 88) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue88_0_1

theorem case2PortKey88_0_1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey88_0_1

theorem case2PortValue88_0_2 : case2RowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 88) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue88_0_2

theorem case2PortKey88_0_2 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey88_0_2

theorem case2PortValue88_0_3 : case2RowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry157.1)
    (case2LookupBlock case2BlockCache 88) = 0) = true
  rw [case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue88_0_3

theorem case2PortKey88_0_3 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey88_0_3

theorem case2PortValue88_0_4 : case2RowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 88) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue88_0_4

theorem case2PortKey88_0_4 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey88_0_4

theorem case2PortValue88_0_5 : case2RowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry158.1)
    (case2LookupBlock case2BlockCache 88) = 0) = true
  rw [case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue88_0_5

theorem case2PortKey88_0_5 : decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey88_0_5

theorem case2PortValues88Part0 : case2R88Part0.all case2RowOk = true := by
  simp only [case2R88Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue88_0_0, case2PortValue88_0_1, case2PortValue88_0_2, case2PortValue88_0_3, case2PortValue88_0_4, case2PortValue88_0_5]
#print axioms case2PortValues88Part0

theorem case2PortKeys88Part0 : case2R88Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R88Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey88_0_0, case2PortKey88_0_1, case2PortKey88_0_2, case2PortKey88_0_3, case2PortKey88_0_4, case2PortKey88_0_5, True.intro⟩
#print axioms case2PortKeys88Part0

theorem case2PortValues88 : case2R88.all case2RowOk = true := case2PortValues88Part0
#print axioms case2PortValues88

theorem case2PortKeys88 : case2R88.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys88Part0
#print axioms case2PortKeys88

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue89_0_0 : case2RowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case2RowKey) = case2BEntry153.1 from rfl, case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue89_0_0

theorem case2PortKey89_0_0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey89_0_0

theorem case2PortValue89_0_1 : case2RowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case2RowKey) = case2BEntry154.1 from rfl, case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue89_0_1

theorem case2PortKey89_0_1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey89_0_1

theorem case2PortValue89_0_2 : case2RowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case2RowKey) = case2BEntry155.1 from rfl, case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue89_0_2

theorem case2PortKey89_0_2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey89_0_2

theorem case2PortValue89_0_3 : case2RowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case2RowKey) = case2BEntry157.1 from rfl, case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue89_0_3

theorem case2PortKey89_0_3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey89_0_3

theorem case2PortValue89_0_4 : case2RowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case2RowKey) = case2BEntry160.1 from rfl, case2PortBLookup160]
  decide +kernel
#print axioms case2PortValue89_0_4

theorem case2PortKey89_0_4 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey89_0_4

theorem case2PortValue89_0_5 : case2RowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case2RowKey) = case2BEntry156.1 from rfl, case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue89_0_5

theorem case2PortKey89_0_5 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey89_0_5

theorem case2PortValue89_0_6 : case2RowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case2RowKey) = case2BEntry158.1 from rfl, case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue89_0_6

theorem case2PortKey89_0_6 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey89_0_6

theorem case2PortValue89_0_7 : case2RowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case2RowKey) = case2BEntry161.1 from rfl, case2PortBLookup161]
  decide +kernel
#print axioms case2PortValue89_0_7

theorem case2PortKey89_0_7 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey89_0_7

theorem case2PortValues89Part0 : case2R89Part0.all case2RowOk = true := by
  simp only [case2R89Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue89_0_0, case2PortValue89_0_1, case2PortValue89_0_2, case2PortValue89_0_3, case2PortValue89_0_4, case2PortValue89_0_5, case2PortValue89_0_6, case2PortValue89_0_7]
#print axioms case2PortValues89Part0

theorem case2PortKeys89Part0 : case2R89Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R89Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey89_0_0, case2PortKey89_0_1, case2PortKey89_0_2, case2PortKey89_0_3, case2PortKey89_0_4, case2PortKey89_0_5, case2PortKey89_0_6, case2PortKey89_0_7, True.intro⟩
#print axioms case2PortKeys89Part0

theorem case2PortValue89_1_0 : case2RowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  unfold case2RowOk case2RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case2RowKey) = case2BEntry162.1 from rfl, case2PortBLookup162]
  decide +kernel
#print axioms case2PortValue89_1_0

theorem case2PortKey89_1_0 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey89_1_0

theorem case2PortValues89Part1 : case2R89Part1.all case2RowOk = true := by
  simp only [case2R89Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue89_1_0]
#print axioms case2PortValues89Part1

theorem case2PortKeys89Part1 : case2R89Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R89Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey89_1_0, True.intro⟩
#print axioms case2PortKeys89Part1

theorem case2PortValues89 : case2R89.all case2RowOk = true := by
  simp only [case2R89, List.all_append, Bool.true_and, case2PortValues89Part0, case2PortValues89Part1]
#print axioms case2PortValues89

theorem case2PortKeys89 : case2R89.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R89, List.all_append, Bool.true_and, case2PortKeys89Part0, case2PortKeys89Part1]
#print axioms case2PortKeys89

end Conjectures.Erdos.P931.FourThree
