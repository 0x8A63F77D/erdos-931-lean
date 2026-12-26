module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch2 : firstBBatch 2 = firstBPart2 := by
  change (firstBTable.drop 56).take 28 = firstBPart2
  rw [firstBPartDrop2]
  exact List.take_left' (l₂ := firstBPartTail3) firstBPartLen2
#print axioms firstPortBatch2

theorem firstPortBValid56 : firstBEntryCheck firstBEntry56 = true := by decide +kernel
#print axioms firstPortBValid56

theorem firstPortBLocal56 : firstBEntry56 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal56

theorem firstPortBValid57 : firstBEntryCheck firstBEntry57 = true := by decide +kernel
#print axioms firstPortBValid57

theorem firstPortBLocal57 : firstBEntry57 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal57

theorem firstPortBValid58 : firstBEntryCheck firstBEntry58 = true := by decide +kernel
#print axioms firstPortBValid58

theorem firstPortBLocal58 : firstBEntry58 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal58

theorem firstPortBValid59 : firstBEntryCheck firstBEntry59 = true := by decide +kernel
#print axioms firstPortBValid59

theorem firstPortBLocal59 : firstBEntry59 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal59

theorem firstPortBValid60 : firstBEntryCheck firstBEntry60 = true := by decide +kernel
#print axioms firstPortBValid60

theorem firstPortBLocal60 : firstBEntry60 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal60

theorem firstPortBValid61 : firstBEntryCheck firstBEntry61 = true := by decide +kernel
#print axioms firstPortBValid61

theorem firstPortBLocal61 : firstBEntry61 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal61

theorem firstPortBValid62 : firstBEntryCheck firstBEntry62 = true := by decide +kernel
#print axioms firstPortBValid62

theorem firstPortBLocal62 : firstBEntry62 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal62

theorem firstPortBValid63 : firstBEntryCheck firstBEntry63 = true := by decide +kernel
#print axioms firstPortBValid63

theorem firstPortBLocal63 : firstBEntry63 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal63

theorem firstPortBValid64 : firstBEntryCheck firstBEntry64 = true := by decide +kernel
#print axioms firstPortBValid64

theorem firstPortBLocal64 : firstBEntry64 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal64

theorem firstPortBValid65 : firstBEntryCheck firstBEntry65 = true := by decide +kernel
#print axioms firstPortBValid65

theorem firstPortBLocal65 : firstBEntry65 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal65

theorem firstPortBValid66 : firstBEntryCheck firstBEntry66 = true := by decide +kernel
#print axioms firstPortBValid66

theorem firstPortBLocal66 : firstBEntry66 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal66

theorem firstPortBValid67 : firstBEntryCheck firstBEntry67 = true := by decide +kernel
#print axioms firstPortBValid67

theorem firstPortBLocal67 : firstBEntry67 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal67

theorem firstPortBValid68 : firstBEntryCheck firstBEntry68 = true := by decide +kernel
#print axioms firstPortBValid68

theorem firstPortBLocal68 : firstBEntry68 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal68

theorem firstPortBValid69 : firstBEntryCheck firstBEntry69 = true := by decide +kernel
#print axioms firstPortBValid69

theorem firstPortBLocal69 : firstBEntry69 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal69

theorem firstPortBValid70 : firstBEntryCheck firstBEntry70 = true := by decide +kernel
#print axioms firstPortBValid70

theorem firstPortBLocal70 : firstBEntry70 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal70

theorem firstPortBValid71 : firstBEntryCheck firstBEntry71 = true := by decide +kernel
#print axioms firstPortBValid71

theorem firstPortBLocal71 : firstBEntry71 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal71

theorem firstPortBValid72 : firstBEntryCheck firstBEntry72 = true := by decide +kernel
#print axioms firstPortBValid72

theorem firstPortBLocal72 : firstBEntry72 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal72

theorem firstPortBValid73 : firstBEntryCheck firstBEntry73 = true := by decide +kernel
#print axioms firstPortBValid73

theorem firstPortBLocal73 : firstBEntry73 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal73

theorem firstPortBValid74 : firstBEntryCheck firstBEntry74 = true := by decide +kernel
#print axioms firstPortBValid74

theorem firstPortBLocal74 : firstBEntry74 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal74

theorem firstPortBValid75 : firstBEntryCheck firstBEntry75 = true := by decide +kernel
#print axioms firstPortBValid75

theorem firstPortBLocal75 : firstBEntry75 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal75

theorem firstPortBValid76 : firstBEntryCheck firstBEntry76 = true := by decide +kernel
#print axioms firstPortBValid76

theorem firstPortBLocal76 : firstBEntry76 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal76

theorem firstPortBValid77 : firstBEntryCheck firstBEntry77 = true := by decide +kernel
#print axioms firstPortBValid77

theorem firstPortBLocal77 : firstBEntry77 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal77

theorem firstPortBValid78 : firstBEntryCheck firstBEntry78 = true := by decide +kernel
#print axioms firstPortBValid78

theorem firstPortBLocal78 : firstBEntry78 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal78

theorem firstPortBValid79 : firstBEntryCheck firstBEntry79 = true := by decide +kernel
#print axioms firstPortBValid79

theorem firstPortBLocal79 : firstBEntry79 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal79

theorem firstPortBValid80 : firstBEntryCheck firstBEntry80 = true := by decide +kernel
#print axioms firstPortBValid80

theorem firstPortBLocal80 : firstBEntry80 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal80

theorem firstPortBValid81 : firstBEntryCheck firstBEntry81 = true := by decide +kernel
#print axioms firstPortBValid81

theorem firstPortBLocal81 : firstBEntry81 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal81

theorem firstPortBValid82 : firstBEntryCheck firstBEntry82 = true := by decide +kernel
#print axioms firstPortBValid82

theorem firstPortBLocal82 : firstBEntry82 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal82

theorem firstPortBValid83 : firstBEntryCheck firstBEntry83 = true := by decide +kernel
#print axioms firstPortBValid83

theorem firstPortBLocal83 : firstBEntry83 ∈ firstBPart2 := by
  have h := List.getElem_mem (l := firstBPart2) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal83

theorem firstBBatchValid2 : (firstBBatch 2).all firstBEntryCheck = true := by
  rw [firstPortBatch2]
  simp only [firstBPart2, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid56, firstPortBValid57, firstPortBValid58, firstPortBValid59, firstPortBValid60, firstPortBValid61, firstPortBValid62, firstPortBValid63, firstPortBValid64, firstPortBValid65, firstPortBValid66, firstPortBValid67, firstPortBValid68, firstPortBValid69, firstPortBValid70, firstPortBValid71, firstPortBValid72, firstPortBValid73, firstPortBValid74, firstPortBValid75, firstPortBValid76, firstPortBValid77, firstPortBValid78, firstPortBValid79, firstPortBValid80, firstPortBValid81, firstPortBValid82, firstPortBValid83]
#print axioms firstBBatchValid2

theorem firstBKeyBatchNodup2 : (firstBKeyBatch 2).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch2]
  decide +kernel
#print axioms firstBKeyBatchNodup2

theorem firstPortBCross2_3 : ∀ a ∈ (firstBPart2.map Prod.fst), ∀ b ∈ (firstBPart3.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross2_3

theorem firstPortBCross2_4 : ∀ a ∈ (firstBPart2.map Prod.fst), ∀ b ∈ (firstBPart4.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross2_4

theorem firstPortBCross2_5 : ∀ a ∈ (firstBPart2.map Prod.fst), ∀ b ∈ (firstBPart5.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross2_5

theorem firstPortBCross2_6 : ∀ a ∈ (firstBPart2.map Prod.fst), ∀ b ∈ (firstBPart6.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross2_6

theorem firstPortBCross2_7 : ∀ a ∈ (firstBPart2.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross2_7

end Conjectures.Erdos.P931.FourThree
