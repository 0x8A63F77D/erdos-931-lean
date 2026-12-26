module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue117_0_0 : firstRowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 117) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue117_0_0

theorem firstPortKey117_0_0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey117_0_0

theorem firstPortValues117Part0 : firstR117Part0.all firstRowOk = true := by
  simp only [firstR117Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue117_0_0]
#print axioms firstPortValues117Part0

theorem firstPortKeys117Part0 : firstR117Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR117Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey117_0_0, True.intro⟩
#print axioms firstPortKeys117Part0

theorem firstPortValues117 : firstR117.all firstRowOk = true := firstPortValues117Part0
#print axioms firstPortValues117

theorem firstPortKeys117 : firstR117.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys117Part0
#print axioms firstPortKeys117

end Conjectures.Erdos.P931.FourThree
