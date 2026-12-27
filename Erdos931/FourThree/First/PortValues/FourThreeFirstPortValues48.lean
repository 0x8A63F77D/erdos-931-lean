module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue48_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 48) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 48) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 48) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 48) firstBEntry47.2))) = true := by decide +kernel

theorem firstPortValue48_0_0 : firstRowOk ((48,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 48 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue48_0_0_batch).1).1))
#print axioms firstPortValue48_0_0

theorem firstPortKey48_0_0 : decide (((48,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey48_0_0

theorem firstPortValue48_0_1 : firstRowOk ((48,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 48 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue48_0_0_batch).1).2))
#print axioms firstPortValue48_0_1

theorem firstPortKey48_0_1 : decide (((48,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey48_0_1

theorem firstPortValue48_0_2 : firstRowOk ((48,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 48 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue48_0_0_batch).2).1))
#print axioms firstPortValue48_0_2

theorem firstPortKey48_0_2 : decide (((48,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey48_0_2

theorem firstPortValue48_0_3 : firstRowOk ((48,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 48 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue48_0_0_batch).2).2))
#print axioms firstPortValue48_0_3

theorem firstPortKey48_0_3 : decide (((48,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey48_0_3

theorem firstPortValues48Part0 : firstR48Part0.all firstRowOk = true := by
  simp only [firstR48Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue48_0_0, firstPortValue48_0_1, firstPortValue48_0_2, firstPortValue48_0_3]
#print axioms firstPortValues48Part0

theorem firstPortKeys48Part0 : firstR48Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR48Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey48_0_0, firstPortKey48_0_1, firstPortKey48_0_2, firstPortKey48_0_3, True.intro⟩
#print axioms firstPortKeys48Part0

theorem firstPortValues48 : firstR48.all firstRowOk = true := firstPortValues48Part0
#print axioms firstPortValues48

theorem firstPortKeys48 : firstR48.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys48Part0
#print axioms firstPortKeys48

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue49_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 49) firstBEntry0.2) = true := by decide +kernel

theorem firstPortValue49_0_0 : firstRowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 49 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero firstPortValue49_0_0_batch))
#print axioms firstPortValue49_0_0

theorem firstPortKey49_0_0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey49_0_0

theorem firstPortValues49Part0 : firstR49Part0.all firstRowOk = true := by
  simp only [firstR49Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue49_0_0]
#print axioms firstPortValues49Part0

theorem firstPortKeys49Part0 : firstR49Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR49Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey49_0_0, True.intro⟩
#print axioms firstPortKeys49Part0

theorem firstPortValues49 : firstR49.all firstRowOk = true := firstPortValues49Part0
#print axioms firstPortValues49

theorem firstPortKeys49 : firstR49.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys49Part0
#print axioms firstPortKeys49

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues50 : firstR50.all firstRowOk = true := rfl
#print axioms firstPortValues50

theorem firstPortKeys50 : firstR50.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys50

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues51 : firstR51.all firstRowOk = true := rfl
#print axioms firstPortValues51

theorem firstPortKeys51 : firstR51.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys51

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues52 : firstR52.all firstRowOk = true := rfl
#print axioms firstPortValues52

theorem firstPortKeys52 : firstR52.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys52

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues53 : firstR53.all firstRowOk = true := rfl
#print axioms firstPortValues53

theorem firstPortKeys53 : firstR53.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys53

end Conjectures.Erdos.P931.FourThree
