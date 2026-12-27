module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue126_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 126) case3BEntry138.2) = true := by decide +kernel

theorem case3PortValue126_0_0 : case3RowOk ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 126 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero case3PortValue126_0_0_batch))
#print axioms case3PortValue126_0_0

theorem case3PortKey126_0_0 : decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey126_0_0

theorem case3PortValues126Part0 : case3R126Part0.all case3RowOk = true := by
  simp only [case3R126Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue126_0_0]
#print axioms case3PortValues126Part0

theorem case3PortKeys126Part0 : case3R126Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R126Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey126_0_0, True.intro⟩
#print axioms case3PortKeys126Part0

theorem case3PortValues126 : case3R126.all case3RowOk = true := case3PortValues126Part0
#print axioms case3PortValues126

theorem case3PortKeys126 : case3R126.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys126Part0
#print axioms case3PortKeys126

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues127 : case3R127.all case3RowOk = true := rfl
#print axioms case3PortValues127

theorem case3PortKeys127 : case3R127.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys127

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues128 : case3R128.all case3RowOk = true := rfl
#print axioms case3PortValues128

theorem case3PortKeys128 : case3R128.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys128

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues129 : case3R129.all case3RowOk = true := rfl
#print axioms case3PortValues129

theorem case3PortKeys129 : case3R129.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys129

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues130 : case3R130.all case3RowOk = true := rfl
#print axioms case3PortValues130

theorem case3PortKeys130 : case3R130.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys130

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue131_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 131) case3BEntry207.2) = true := by decide +kernel

theorem case3PortValue131_0_0 : case3RowOk ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 131 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero case3PortValue131_0_0_batch))
#print axioms case3PortValue131_0_0

theorem case3PortKey131_0_0 : decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey131_0_0

theorem case3PortValues131Part0 : case3R131Part0.all case3RowOk = true := by
  simp only [case3R131Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue131_0_0]
#print axioms case3PortValues131Part0

theorem case3PortKeys131Part0 : case3R131Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R131Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey131_0_0, True.intro⟩
#print axioms case3PortKeys131Part0

theorem case3PortValues131 : case3R131.all case3RowOk = true := case3PortValues131Part0
#print axioms case3PortValues131

theorem case3PortKeys131 : case3R131.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys131Part0
#print axioms case3PortKeys131

end Conjectures.Erdos.P931.FourThree
