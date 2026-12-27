module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues108 : case2R108.all case2RowOk = true := rfl
#print axioms case2PortValues108

theorem case2PortKeys108 : case2R108.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys108

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue109_0_0 : case2RowOk ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 109) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue109_0_0

theorem case2PortKey109_0_0 : decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey109_0_0

theorem case2PortValues109Part0 : case2R109Part0.all case2RowOk = true := by
  simp only [case2R109Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue109_0_0]
#print axioms case2PortValues109Part0

theorem case2PortKeys109Part0 : case2R109Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R109Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey109_0_0, True.intro⟩
#print axioms case2PortKeys109Part0

theorem case2PortValues109 : case2R109.all case2RowOk = true := case2PortValues109Part0
#print axioms case2PortValues109

theorem case2PortKeys109 : case2R109.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys109Part0
#print axioms case2PortKeys109

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue110_0_0 : case2RowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 110) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue110_0_0

theorem case2PortKey110_0_0 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey110_0_0

theorem case2PortValue110_0_1 : case2RowOk ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 110) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue110_0_1

theorem case2PortKey110_0_1 : decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey110_0_1

theorem case2PortValues110Part0 : case2R110Part0.all case2RowOk = true := by
  simp only [case2R110Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue110_0_0, case2PortValue110_0_1]
#print axioms case2PortValues110Part0

theorem case2PortKeys110Part0 : case2R110Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R110Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey110_0_0, case2PortKey110_0_1, True.intro⟩
#print axioms case2PortKeys110Part0

theorem case2PortValues110 : case2R110.all case2RowOk = true := case2PortValues110Part0
#print axioms case2PortValues110

theorem case2PortKeys110 : case2R110.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys110Part0
#print axioms case2PortKeys110

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue111_0_0 : case2RowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue111_0_0

theorem case2PortKey111_0_0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey111_0_0

theorem case2PortValue111_0_1 : case2RowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue111_0_1

theorem case2PortKey111_0_1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey111_0_1

theorem case2PortValue111_0_2 : case2RowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue111_0_2

theorem case2PortKey111_0_2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey111_0_2

theorem case2PortValue111_0_3 : case2RowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue111_0_3

theorem case2PortKey111_0_3 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey111_0_3

theorem case2PortValues111Part0 : case2R111Part0.all case2RowOk = true := by
  simp only [case2R111Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue111_0_0, case2PortValue111_0_1, case2PortValue111_0_2, case2PortValue111_0_3]
#print axioms case2PortValues111Part0

theorem case2PortKeys111Part0 : case2R111Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R111Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey111_0_0, case2PortKey111_0_1, case2PortKey111_0_2, case2PortKey111_0_3, True.intro⟩
#print axioms case2PortKeys111Part0

theorem case2PortValues111 : case2R111.all case2RowOk = true := case2PortValues111Part0
#print axioms case2PortValues111

theorem case2PortKeys111 : case2R111.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys111Part0
#print axioms case2PortKeys111

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue112_0_0 : case2RowOk ((112,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 112) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue112_0_0

theorem case2PortKey112_0_0 : decide (((112,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey112_0_0

theorem case2PortValue112_0_1 : case2RowOk ((112,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 112) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue112_0_1

theorem case2PortKey112_0_1 : decide (((112,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey112_0_1

theorem case2PortValues112Part0 : case2R112Part0.all case2RowOk = true := by
  simp only [case2R112Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue112_0_0, case2PortValue112_0_1]
#print axioms case2PortValues112Part0

theorem case2PortKeys112Part0 : case2R112Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R112Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey112_0_0, case2PortKey112_0_1, True.intro⟩
#print axioms case2PortKeys112Part0

theorem case2PortValues112 : case2R112.all case2RowOk = true := case2PortValues112Part0
#print axioms case2PortValues112

theorem case2PortKeys112 : case2R112.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys112Part0
#print axioms case2PortKeys112

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues113 : case2R113.all case2RowOk = true := rfl
#print axioms case2PortValues113

theorem case2PortKeys113 : case2R113.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys113

end Conjectures.Erdos.P931.FourThree
