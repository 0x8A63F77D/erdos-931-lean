module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch2 : case3BBatch 2 = case3BPart2 := by
  change (case3BTable.drop 56).take 28 = case3BPart2
  rw [case3BPartDrop2]
  exact List.take_left' (l₂ := case3BPartTail3) case3BPartLen2
#print axioms case3PortBatch2

theorem case3PortBValid56 : case3BEntryCheck case3BEntry56 = true := by decide +kernel
#print axioms case3PortBValid56

theorem case3PortBLocal56 : case3BEntry56 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal56

theorem case3PortBValid57 : case3BEntryCheck case3BEntry57 = true := by decide +kernel
#print axioms case3PortBValid57

theorem case3PortBLocal57 : case3BEntry57 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal57

theorem case3PortBValid58 : case3BEntryCheck case3BEntry58 = true := by decide +kernel
#print axioms case3PortBValid58

theorem case3PortBLocal58 : case3BEntry58 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal58

theorem case3PortBValid59 : case3BEntryCheck case3BEntry59 = true := by decide +kernel
#print axioms case3PortBValid59

theorem case3PortBLocal59 : case3BEntry59 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal59

theorem case3PortBValid60 : case3BEntryCheck case3BEntry60 = true := by decide +kernel
#print axioms case3PortBValid60

theorem case3PortBLocal60 : case3BEntry60 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal60

theorem case3PortBValid61 : case3BEntryCheck case3BEntry61 = true := by decide +kernel
#print axioms case3PortBValid61

theorem case3PortBLocal61 : case3BEntry61 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal61

theorem case3PortBValid62 : case3BEntryCheck case3BEntry62 = true := by decide +kernel
#print axioms case3PortBValid62

theorem case3PortBLocal62 : case3BEntry62 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal62

theorem case3PortBValid63 : case3BEntryCheck case3BEntry63 = true := by decide +kernel
#print axioms case3PortBValid63

theorem case3PortBLocal63 : case3BEntry63 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal63

theorem case3PortBValid64 : case3BEntryCheck case3BEntry64 = true := by decide +kernel
#print axioms case3PortBValid64

theorem case3PortBLocal64 : case3BEntry64 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal64

theorem case3PortBValid65 : case3BEntryCheck case3BEntry65 = true := by decide +kernel
#print axioms case3PortBValid65

theorem case3PortBLocal65 : case3BEntry65 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal65

theorem case3PortBValid66 : case3BEntryCheck case3BEntry66 = true := by decide +kernel
#print axioms case3PortBValid66

theorem case3PortBLocal66 : case3BEntry66 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal66

theorem case3PortBValid67 : case3BEntryCheck case3BEntry67 = true := by decide +kernel
#print axioms case3PortBValid67

theorem case3PortBLocal67 : case3BEntry67 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal67

theorem case3PortBValid68 : case3BEntryCheck case3BEntry68 = true := by decide +kernel
#print axioms case3PortBValid68

theorem case3PortBLocal68 : case3BEntry68 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal68

theorem case3PortBValid69 : case3BEntryCheck case3BEntry69 = true := by decide +kernel
#print axioms case3PortBValid69

theorem case3PortBLocal69 : case3BEntry69 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal69

theorem case3PortBValid70 : case3BEntryCheck case3BEntry70 = true := by decide +kernel
#print axioms case3PortBValid70

theorem case3PortBLocal70 : case3BEntry70 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal70

theorem case3PortBValid71 : case3BEntryCheck case3BEntry71 = true := by decide +kernel
#print axioms case3PortBValid71

theorem case3PortBLocal71 : case3BEntry71 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal71

theorem case3PortBValid72 : case3BEntryCheck case3BEntry72 = true := by decide +kernel
#print axioms case3PortBValid72

theorem case3PortBLocal72 : case3BEntry72 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal72

theorem case3PortBValid73 : case3BEntryCheck case3BEntry73 = true := by decide +kernel
#print axioms case3PortBValid73

theorem case3PortBLocal73 : case3BEntry73 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal73

theorem case3PortBValid74 : case3BEntryCheck case3BEntry74 = true := by decide +kernel
#print axioms case3PortBValid74

theorem case3PortBLocal74 : case3BEntry74 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal74

theorem case3PortBValid75 : case3BEntryCheck case3BEntry75 = true := by decide +kernel
#print axioms case3PortBValid75

theorem case3PortBLocal75 : case3BEntry75 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal75

theorem case3PortBValid76 : case3BEntryCheck case3BEntry76 = true := by decide +kernel
#print axioms case3PortBValid76

theorem case3PortBLocal76 : case3BEntry76 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal76

theorem case3PortBValid77 : case3BEntryCheck case3BEntry77 = true := by decide +kernel
#print axioms case3PortBValid77

theorem case3PortBLocal77 : case3BEntry77 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal77

theorem case3PortBValid78 : case3BEntryCheck case3BEntry78 = true := by decide +kernel
#print axioms case3PortBValid78

theorem case3PortBLocal78 : case3BEntry78 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal78

theorem case3PortBValid79 : case3BEntryCheck case3BEntry79 = true := by decide +kernel
#print axioms case3PortBValid79

theorem case3PortBLocal79 : case3BEntry79 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal79

theorem case3PortBValid80 : case3BEntryCheck case3BEntry80 = true := by decide +kernel
#print axioms case3PortBValid80

theorem case3PortBLocal80 : case3BEntry80 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal80

theorem case3PortBValid81 : case3BEntryCheck case3BEntry81 = true := by decide +kernel
#print axioms case3PortBValid81

theorem case3PortBLocal81 : case3BEntry81 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal81

theorem case3PortBValid82 : case3BEntryCheck case3BEntry82 = true := by decide +kernel
#print axioms case3PortBValid82

theorem case3PortBLocal82 : case3BEntry82 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal82

theorem case3PortBValid83 : case3BEntryCheck case3BEntry83 = true := by decide +kernel
#print axioms case3PortBValid83

theorem case3PortBLocal83 : case3BEntry83 ∈ case3BPart2 := by
  have h := List.getElem_mem (l := case3BPart2) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal83

theorem case3BBatchValid2 : (case3BBatch 2).all case3BEntryCheck = true := by
  rw [case3PortBatch2]
  simp only [case3BPart2, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid56, case3PortBValid57, case3PortBValid58, case3PortBValid59, case3PortBValid60, case3PortBValid61, case3PortBValid62, case3PortBValid63, case3PortBValid64, case3PortBValid65, case3PortBValid66, case3PortBValid67, case3PortBValid68, case3PortBValid69, case3PortBValid70, case3PortBValid71, case3PortBValid72, case3PortBValid73, case3PortBValid74, case3PortBValid75, case3PortBValid76, case3PortBValid77, case3PortBValid78, case3PortBValid79, case3PortBValid80, case3PortBValid81, case3PortBValid82, case3PortBValid83]
#print axioms case3BBatchValid2

theorem case3BKeyBatchNodup2 : (case3BKeyBatch 2).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch2]
  decide +kernel
#print axioms case3BKeyBatchNodup2

theorem case3PortBCross2_3 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart3.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_3

theorem case3PortBCross2_4 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart4.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_4

theorem case3PortBCross2_5 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart5.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_5

theorem case3PortBCross2_6 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart6.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_6

theorem case3PortBCross2_7 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_7

theorem case3PortBCross2_8 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_8

theorem case3PortBCross2_9 : ∀ a ∈ (case3BPart2.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross2_9

end Conjectures.Erdos.P931.FourThree
