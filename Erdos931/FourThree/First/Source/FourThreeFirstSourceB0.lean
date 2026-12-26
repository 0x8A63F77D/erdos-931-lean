module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch0 : firstBBatch 0 = firstBPart0 := by
  change (firstBTable.drop 0).take 28 = firstBPart0
  rw [firstBPartDrop0]
  exact List.take_left' (l₂ := firstBPartTail1) firstBPartLen0
#print axioms firstPortBatch0

theorem firstPortBValid0 : firstBEntryCheck firstBEntry0 = true := by decide +kernel
#print axioms firstPortBValid0

theorem firstPortBLocal0 : firstBEntry0 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal0

theorem firstPortBValid1 : firstBEntryCheck firstBEntry1 = true := by decide +kernel
#print axioms firstPortBValid1

theorem firstPortBLocal1 : firstBEntry1 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal1

theorem firstPortBValid2 : firstBEntryCheck firstBEntry2 = true := by decide +kernel
#print axioms firstPortBValid2

theorem firstPortBLocal2 : firstBEntry2 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal2

theorem firstPortBValid3 : firstBEntryCheck firstBEntry3 = true := by decide +kernel
#print axioms firstPortBValid3

theorem firstPortBLocal3 : firstBEntry3 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal3

theorem firstPortBValid4 : firstBEntryCheck firstBEntry4 = true := by decide +kernel
#print axioms firstPortBValid4

theorem firstPortBLocal4 : firstBEntry4 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal4

theorem firstPortBValid5 : firstBEntryCheck firstBEntry5 = true := by decide +kernel
#print axioms firstPortBValid5

theorem firstPortBLocal5 : firstBEntry5 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal5

theorem firstPortBValid6 : firstBEntryCheck firstBEntry6 = true := by decide +kernel
#print axioms firstPortBValid6

theorem firstPortBLocal6 : firstBEntry6 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal6

theorem firstPortBValid7 : firstBEntryCheck firstBEntry7 = true := by decide +kernel
#print axioms firstPortBValid7

theorem firstPortBLocal7 : firstBEntry7 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal7

theorem firstPortBValid8 : firstBEntryCheck firstBEntry8 = true := by decide +kernel
#print axioms firstPortBValid8

theorem firstPortBLocal8 : firstBEntry8 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal8

theorem firstPortBValid9 : firstBEntryCheck firstBEntry9 = true := by decide +kernel
#print axioms firstPortBValid9

theorem firstPortBLocal9 : firstBEntry9 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal9

theorem firstPortBValid10 : firstBEntryCheck firstBEntry10 = true := by decide +kernel
#print axioms firstPortBValid10

theorem firstPortBLocal10 : firstBEntry10 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal10

theorem firstPortBValid11 : firstBEntryCheck firstBEntry11 = true := by decide +kernel
#print axioms firstPortBValid11

theorem firstPortBLocal11 : firstBEntry11 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal11

theorem firstPortBValid12 : firstBEntryCheck firstBEntry12 = true := by decide +kernel
#print axioms firstPortBValid12

theorem firstPortBLocal12 : firstBEntry12 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal12

theorem firstPortBValid13 : firstBEntryCheck firstBEntry13 = true := by decide +kernel
#print axioms firstPortBValid13

theorem firstPortBLocal13 : firstBEntry13 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal13

theorem firstPortBValid14 : firstBEntryCheck firstBEntry14 = true := by decide +kernel
#print axioms firstPortBValid14

theorem firstPortBLocal14 : firstBEntry14 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal14

theorem firstPortBValid15 : firstBEntryCheck firstBEntry15 = true := by decide +kernel
#print axioms firstPortBValid15

theorem firstPortBLocal15 : firstBEntry15 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal15

theorem firstPortBValid16 : firstBEntryCheck firstBEntry16 = true := by decide +kernel
#print axioms firstPortBValid16

theorem firstPortBLocal16 : firstBEntry16 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal16

theorem firstPortBValid17 : firstBEntryCheck firstBEntry17 = true := by decide +kernel
#print axioms firstPortBValid17

theorem firstPortBLocal17 : firstBEntry17 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal17

theorem firstPortBValid18 : firstBEntryCheck firstBEntry18 = true := by decide +kernel
#print axioms firstPortBValid18

theorem firstPortBLocal18 : firstBEntry18 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal18

theorem firstPortBValid19 : firstBEntryCheck firstBEntry19 = true := by decide +kernel
#print axioms firstPortBValid19

theorem firstPortBLocal19 : firstBEntry19 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal19

theorem firstPortBValid20 : firstBEntryCheck firstBEntry20 = true := by decide +kernel
#print axioms firstPortBValid20

theorem firstPortBLocal20 : firstBEntry20 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal20

theorem firstPortBValid21 : firstBEntryCheck firstBEntry21 = true := by decide +kernel
#print axioms firstPortBValid21

theorem firstPortBLocal21 : firstBEntry21 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal21

theorem firstPortBValid22 : firstBEntryCheck firstBEntry22 = true := by decide +kernel
#print axioms firstPortBValid22

theorem firstPortBLocal22 : firstBEntry22 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal22

theorem firstPortBValid23 : firstBEntryCheck firstBEntry23 = true := by decide +kernel
#print axioms firstPortBValid23

theorem firstPortBLocal23 : firstBEntry23 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal23

theorem firstPortBValid24 : firstBEntryCheck firstBEntry24 = true := by decide +kernel
#print axioms firstPortBValid24

theorem firstPortBLocal24 : firstBEntry24 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal24

theorem firstPortBValid25 : firstBEntryCheck firstBEntry25 = true := by decide +kernel
#print axioms firstPortBValid25

theorem firstPortBLocal25 : firstBEntry25 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal25

theorem firstPortBValid26 : firstBEntryCheck firstBEntry26 = true := by decide +kernel
#print axioms firstPortBValid26

theorem firstPortBLocal26 : firstBEntry26 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal26

theorem firstPortBValid27 : firstBEntryCheck firstBEntry27 = true := by decide +kernel
#print axioms firstPortBValid27

theorem firstPortBLocal27 : firstBEntry27 ∈ firstBPart0 := by
  have h := List.getElem_mem (l := firstBPart0) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal27

theorem firstBBatchValid0 : (firstBBatch 0).all firstBEntryCheck = true := by
  rw [firstPortBatch0]
  simp only [firstBPart0, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid0, firstPortBValid1, firstPortBValid2, firstPortBValid3, firstPortBValid4, firstPortBValid5, firstPortBValid6, firstPortBValid7, firstPortBValid8, firstPortBValid9, firstPortBValid10, firstPortBValid11, firstPortBValid12, firstPortBValid13, firstPortBValid14, firstPortBValid15, firstPortBValid16, firstPortBValid17, firstPortBValid18, firstPortBValid19, firstPortBValid20, firstPortBValid21, firstPortBValid22, firstPortBValid23, firstPortBValid24, firstPortBValid25, firstPortBValid26, firstPortBValid27]
#print axioms firstBBatchValid0

theorem firstBKeyBatchNodup0 : (firstBKeyBatch 0).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch0]
  decide +kernel
#print axioms firstBKeyBatchNodup0

theorem firstPortBCross0_1 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart1.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_1

theorem firstPortBCross0_2 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart2.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_2

theorem firstPortBCross0_3 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart3.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_3

theorem firstPortBCross0_4 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart4.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_4

theorem firstPortBCross0_5 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart5.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_5

theorem firstPortBCross0_6 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart6.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_6

theorem firstPortBCross0_7 : ∀ a ∈ (firstBPart0.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross0_7

end Conjectures.Erdos.P931.FourThree
