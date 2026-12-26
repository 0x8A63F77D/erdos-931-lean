module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch2 : case2BBatch 2 = case2BPart2 := by
  change (case2BTable.drop 56).take 28 = case2BPart2
  rw [case2BPartDrop2]
  exact List.take_left' (l₂ := case2BPartTail3) case2BPartLen2
#print axioms case2PortBatch2

theorem case2PortBValid56 : case2BEntryCheck case2BEntry56 = true := by decide +kernel
#print axioms case2PortBValid56

theorem case2PortBLocal56 : case2BEntry56 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal56

theorem case2PortBValid57 : case2BEntryCheck case2BEntry57 = true := by decide +kernel
#print axioms case2PortBValid57

theorem case2PortBLocal57 : case2BEntry57 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal57

theorem case2PortBValid58 : case2BEntryCheck case2BEntry58 = true := by decide +kernel
#print axioms case2PortBValid58

theorem case2PortBLocal58 : case2BEntry58 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal58

theorem case2PortBValid59 : case2BEntryCheck case2BEntry59 = true := by decide +kernel
#print axioms case2PortBValid59

theorem case2PortBLocal59 : case2BEntry59 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal59

theorem case2PortBValid60 : case2BEntryCheck case2BEntry60 = true := by decide +kernel
#print axioms case2PortBValid60

theorem case2PortBLocal60 : case2BEntry60 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal60

theorem case2PortBValid61 : case2BEntryCheck case2BEntry61 = true := by decide +kernel
#print axioms case2PortBValid61

theorem case2PortBLocal61 : case2BEntry61 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal61

theorem case2PortBValid62 : case2BEntryCheck case2BEntry62 = true := by decide +kernel
#print axioms case2PortBValid62

theorem case2PortBLocal62 : case2BEntry62 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal62

theorem case2PortBValid63 : case2BEntryCheck case2BEntry63 = true := by decide +kernel
#print axioms case2PortBValid63

theorem case2PortBLocal63 : case2BEntry63 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal63

theorem case2PortBValid64 : case2BEntryCheck case2BEntry64 = true := by decide +kernel
#print axioms case2PortBValid64

theorem case2PortBLocal64 : case2BEntry64 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal64

theorem case2PortBValid65 : case2BEntryCheck case2BEntry65 = true := by decide +kernel
#print axioms case2PortBValid65

theorem case2PortBLocal65 : case2BEntry65 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal65

theorem case2PortBValid66 : case2BEntryCheck case2BEntry66 = true := by decide +kernel
#print axioms case2PortBValid66

theorem case2PortBLocal66 : case2BEntry66 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal66

theorem case2PortBValid67 : case2BEntryCheck case2BEntry67 = true := by decide +kernel
#print axioms case2PortBValid67

theorem case2PortBLocal67 : case2BEntry67 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal67

theorem case2PortBValid68 : case2BEntryCheck case2BEntry68 = true := by decide +kernel
#print axioms case2PortBValid68

theorem case2PortBLocal68 : case2BEntry68 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal68

theorem case2PortBValid69 : case2BEntryCheck case2BEntry69 = true := by decide +kernel
#print axioms case2PortBValid69

theorem case2PortBLocal69 : case2BEntry69 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal69

theorem case2PortBValid70 : case2BEntryCheck case2BEntry70 = true := by decide +kernel
#print axioms case2PortBValid70

theorem case2PortBLocal70 : case2BEntry70 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal70

theorem case2PortBValid71 : case2BEntryCheck case2BEntry71 = true := by decide +kernel
#print axioms case2PortBValid71

theorem case2PortBLocal71 : case2BEntry71 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal71

theorem case2PortBValid72 : case2BEntryCheck case2BEntry72 = true := by decide +kernel
#print axioms case2PortBValid72

theorem case2PortBLocal72 : case2BEntry72 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal72

theorem case2PortBValid73 : case2BEntryCheck case2BEntry73 = true := by decide +kernel
#print axioms case2PortBValid73

theorem case2PortBLocal73 : case2BEntry73 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal73

theorem case2PortBValid74 : case2BEntryCheck case2BEntry74 = true := by decide +kernel
#print axioms case2PortBValid74

theorem case2PortBLocal74 : case2BEntry74 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal74

theorem case2PortBValid75 : case2BEntryCheck case2BEntry75 = true := by decide +kernel
#print axioms case2PortBValid75

theorem case2PortBLocal75 : case2BEntry75 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal75

theorem case2PortBValid76 : case2BEntryCheck case2BEntry76 = true := by decide +kernel
#print axioms case2PortBValid76

theorem case2PortBLocal76 : case2BEntry76 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal76

theorem case2PortBValid77 : case2BEntryCheck case2BEntry77 = true := by decide +kernel
#print axioms case2PortBValid77

theorem case2PortBLocal77 : case2BEntry77 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal77

theorem case2PortBValid78 : case2BEntryCheck case2BEntry78 = true := by decide +kernel
#print axioms case2PortBValid78

theorem case2PortBLocal78 : case2BEntry78 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal78

theorem case2PortBValid79 : case2BEntryCheck case2BEntry79 = true := by decide +kernel
#print axioms case2PortBValid79

theorem case2PortBLocal79 : case2BEntry79 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal79

theorem case2PortBValid80 : case2BEntryCheck case2BEntry80 = true := by decide +kernel
#print axioms case2PortBValid80

theorem case2PortBLocal80 : case2BEntry80 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal80

theorem case2PortBValid81 : case2BEntryCheck case2BEntry81 = true := by decide +kernel
#print axioms case2PortBValid81

theorem case2PortBLocal81 : case2BEntry81 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal81

theorem case2PortBValid82 : case2BEntryCheck case2BEntry82 = true := by decide +kernel
#print axioms case2PortBValid82

theorem case2PortBLocal82 : case2BEntry82 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal82

theorem case2PortBValid83 : case2BEntryCheck case2BEntry83 = true := by decide +kernel
#print axioms case2PortBValid83

theorem case2PortBLocal83 : case2BEntry83 ∈ case2BPart2 := by
  have h := List.getElem_mem (l := case2BPart2) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal83

theorem case2BBatchValid2 : (case2BBatch 2).all case2BEntryCheck = true := by
  rw [case2PortBatch2]
  simp only [case2BPart2, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid56, case2PortBValid57, case2PortBValid58, case2PortBValid59, case2PortBValid60, case2PortBValid61, case2PortBValid62, case2PortBValid63, case2PortBValid64, case2PortBValid65, case2PortBValid66, case2PortBValid67, case2PortBValid68, case2PortBValid69, case2PortBValid70, case2PortBValid71, case2PortBValid72, case2PortBValid73, case2PortBValid74, case2PortBValid75, case2PortBValid76, case2PortBValid77, case2PortBValid78, case2PortBValid79, case2PortBValid80, case2PortBValid81, case2PortBValid82, case2PortBValid83]
#print axioms case2BBatchValid2

theorem case2BKeyBatchNodup2 : (case2BKeyBatch 2).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch2]
  decide +kernel
#print axioms case2BKeyBatchNodup2

theorem case2PortBCross2_3 : ∀ a ∈ (case2BPart2.map Prod.fst), ∀ b ∈ (case2BPart3.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross2_3

theorem case2PortBCross2_4 : ∀ a ∈ (case2BPart2.map Prod.fst), ∀ b ∈ (case2BPart4.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross2_4

theorem case2PortBCross2_5 : ∀ a ∈ (case2BPart2.map Prod.fst), ∀ b ∈ (case2BPart5.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross2_5

theorem case2PortBCross2_6 : ∀ a ∈ (case2BPart2.map Prod.fst), ∀ b ∈ (case2BPart6.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross2_6

theorem case2PortBCross2_7 : ∀ a ∈ (case2BPart2.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross2_7

end Conjectures.Erdos.P931.FourThree
