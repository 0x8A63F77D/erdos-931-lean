module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch7 : case2BBatch 7 = case2BPart7 := by
  change (case2BTable.drop 196).take 28 = case2BPart7
  rw [case2BPartDrop7]
  rfl
#print axioms case2PortBatch7

theorem case2PortBValid196 : case2BEntryCheck case2BEntry196 = true := by decide +kernel
#print axioms case2PortBValid196

theorem case2PortBLocal196 : case2BEntry196 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal196

theorem case2PortBValid197 : case2BEntryCheck case2BEntry197 = true := by decide +kernel
#print axioms case2PortBValid197

theorem case2PortBLocal197 : case2BEntry197 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal197

theorem case2PortBValid198 : case2BEntryCheck case2BEntry198 = true := by decide +kernel
#print axioms case2PortBValid198

theorem case2PortBLocal198 : case2BEntry198 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal198

theorem case2PortBValid199 : case2BEntryCheck case2BEntry199 = true := by decide +kernel
#print axioms case2PortBValid199

theorem case2PortBLocal199 : case2BEntry199 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal199

theorem case2PortBValid200 : case2BEntryCheck case2BEntry200 = true := by decide +kernel
#print axioms case2PortBValid200

theorem case2PortBLocal200 : case2BEntry200 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal200

theorem case2PortBValid201 : case2BEntryCheck case2BEntry201 = true := by decide +kernel
#print axioms case2PortBValid201

theorem case2PortBLocal201 : case2BEntry201 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal201

theorem case2PortBValid202 : case2BEntryCheck case2BEntry202 = true := by decide +kernel
#print axioms case2PortBValid202

theorem case2PortBLocal202 : case2BEntry202 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal202

theorem case2PortBValid203 : case2BEntryCheck case2BEntry203 = true := by decide +kernel
#print axioms case2PortBValid203

theorem case2PortBLocal203 : case2BEntry203 ∈ case2BPart7 := by
  have h := List.getElem_mem (l := case2BPart7) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal203

theorem case2BBatchValid7 : (case2BBatch 7).all case2BEntryCheck = true := by
  rw [case2PortBatch7]
  simp only [case2BPart7, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid196, case2PortBValid197, case2PortBValid198, case2PortBValid199, case2PortBValid200, case2PortBValid201, case2PortBValid202, case2PortBValid203]
#print axioms case2BBatchValid7

theorem case2BKeyBatchNodup7 : (case2BKeyBatch 7).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch7]
  decide +kernel
#print axioms case2BKeyBatchNodup7

end Conjectures.Erdos.P931.FourThree
