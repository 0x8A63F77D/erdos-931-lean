module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch0 : case3BBatch 0 = case3BPart0 := by
  change (case3BTable.drop 0).take 28 = case3BPart0
  rw [case3BPartDrop0]
  exact List.take_left' (l₂ := case3BPartTail1) case3BPartLen0
#print axioms case3PortBatch0

theorem case3PortBValid0 : case3BEntryCheck case3BEntry0 = true := by decide +kernel
#print axioms case3PortBValid0

theorem case3PortBLocal0 : case3BEntry0 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal0

theorem case3PortBValid1 : case3BEntryCheck case3BEntry1 = true := by decide +kernel
#print axioms case3PortBValid1

theorem case3PortBLocal1 : case3BEntry1 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal1

theorem case3PortBValid2 : case3BEntryCheck case3BEntry2 = true := by decide +kernel
#print axioms case3PortBValid2

theorem case3PortBLocal2 : case3BEntry2 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal2

theorem case3PortBValid3 : case3BEntryCheck case3BEntry3 = true := by decide +kernel
#print axioms case3PortBValid3

theorem case3PortBLocal3 : case3BEntry3 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal3

theorem case3PortBValid4 : case3BEntryCheck case3BEntry4 = true := by decide +kernel
#print axioms case3PortBValid4

theorem case3PortBLocal4 : case3BEntry4 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal4

theorem case3PortBValid5 : case3BEntryCheck case3BEntry5 = true := by decide +kernel
#print axioms case3PortBValid5

theorem case3PortBLocal5 : case3BEntry5 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal5

theorem case3PortBValid6 : case3BEntryCheck case3BEntry6 = true := by decide +kernel
#print axioms case3PortBValid6

theorem case3PortBLocal6 : case3BEntry6 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal6

theorem case3PortBValid7 : case3BEntryCheck case3BEntry7 = true := by decide +kernel
#print axioms case3PortBValid7

theorem case3PortBLocal7 : case3BEntry7 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal7

theorem case3PortBValid8 : case3BEntryCheck case3BEntry8 = true := by decide +kernel
#print axioms case3PortBValid8

theorem case3PortBLocal8 : case3BEntry8 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal8

theorem case3PortBValid9 : case3BEntryCheck case3BEntry9 = true := by decide +kernel
#print axioms case3PortBValid9

theorem case3PortBLocal9 : case3BEntry9 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal9

theorem case3PortBValid10 : case3BEntryCheck case3BEntry10 = true := by decide +kernel
#print axioms case3PortBValid10

theorem case3PortBLocal10 : case3BEntry10 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal10

theorem case3PortBValid11 : case3BEntryCheck case3BEntry11 = true := by decide +kernel
#print axioms case3PortBValid11

theorem case3PortBLocal11 : case3BEntry11 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal11

theorem case3PortBValid12 : case3BEntryCheck case3BEntry12 = true := by decide +kernel
#print axioms case3PortBValid12

theorem case3PortBLocal12 : case3BEntry12 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal12

theorem case3PortBValid13 : case3BEntryCheck case3BEntry13 = true := by decide +kernel
#print axioms case3PortBValid13

theorem case3PortBLocal13 : case3BEntry13 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal13

theorem case3PortBValid14 : case3BEntryCheck case3BEntry14 = true := by decide +kernel
#print axioms case3PortBValid14

theorem case3PortBLocal14 : case3BEntry14 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal14

theorem case3PortBValid15 : case3BEntryCheck case3BEntry15 = true := by decide +kernel
#print axioms case3PortBValid15

theorem case3PortBLocal15 : case3BEntry15 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal15

theorem case3PortBValid16 : case3BEntryCheck case3BEntry16 = true := by decide +kernel
#print axioms case3PortBValid16

theorem case3PortBLocal16 : case3BEntry16 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal16

theorem case3PortBValid17 : case3BEntryCheck case3BEntry17 = true := by decide +kernel
#print axioms case3PortBValid17

theorem case3PortBLocal17 : case3BEntry17 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal17

theorem case3PortBValid18 : case3BEntryCheck case3BEntry18 = true := by decide +kernel
#print axioms case3PortBValid18

theorem case3PortBLocal18 : case3BEntry18 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal18

theorem case3PortBValid19 : case3BEntryCheck case3BEntry19 = true := by decide +kernel
#print axioms case3PortBValid19

theorem case3PortBLocal19 : case3BEntry19 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal19

theorem case3PortBValid20 : case3BEntryCheck case3BEntry20 = true := by decide +kernel
#print axioms case3PortBValid20

theorem case3PortBLocal20 : case3BEntry20 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal20

theorem case3PortBValid21 : case3BEntryCheck case3BEntry21 = true := by decide +kernel
#print axioms case3PortBValid21

theorem case3PortBLocal21 : case3BEntry21 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal21

theorem case3PortBValid22 : case3BEntryCheck case3BEntry22 = true := by decide +kernel
#print axioms case3PortBValid22

theorem case3PortBLocal22 : case3BEntry22 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal22

theorem case3PortBValid23 : case3BEntryCheck case3BEntry23 = true := by decide +kernel
#print axioms case3PortBValid23

theorem case3PortBLocal23 : case3BEntry23 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal23

theorem case3PortBValid24 : case3BEntryCheck case3BEntry24 = true := by decide +kernel
#print axioms case3PortBValid24

theorem case3PortBLocal24 : case3BEntry24 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal24

theorem case3PortBValid25 : case3BEntryCheck case3BEntry25 = true := by decide +kernel
#print axioms case3PortBValid25

theorem case3PortBLocal25 : case3BEntry25 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal25

theorem case3PortBValid26 : case3BEntryCheck case3BEntry26 = true := by decide +kernel
#print axioms case3PortBValid26

theorem case3PortBLocal26 : case3BEntry26 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal26

theorem case3PortBValid27 : case3BEntryCheck case3BEntry27 = true := by decide +kernel
#print axioms case3PortBValid27

theorem case3PortBLocal27 : case3BEntry27 ∈ case3BPart0 := by
  have h := List.getElem_mem (l := case3BPart0) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal27

theorem case3BBatchValid0 : (case3BBatch 0).all case3BEntryCheck = true := by
  rw [case3PortBatch0]
  simp only [case3BPart0, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid0, case3PortBValid1, case3PortBValid2, case3PortBValid3, case3PortBValid4, case3PortBValid5, case3PortBValid6, case3PortBValid7, case3PortBValid8, case3PortBValid9, case3PortBValid10, case3PortBValid11, case3PortBValid12, case3PortBValid13, case3PortBValid14, case3PortBValid15, case3PortBValid16, case3PortBValid17, case3PortBValid18, case3PortBValid19, case3PortBValid20, case3PortBValid21, case3PortBValid22, case3PortBValid23, case3PortBValid24, case3PortBValid25, case3PortBValid26, case3PortBValid27]
#print axioms case3BBatchValid0

theorem case3BKeyBatchNodup0 : (case3BKeyBatch 0).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch0]
  decide +kernel
#print axioms case3BKeyBatchNodup0

theorem case3PortBCross0_1 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart1.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_1

theorem case3PortBCross0_2 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart2.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_2

theorem case3PortBCross0_3 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart3.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_3

theorem case3PortBCross0_4 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart4.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_4

theorem case3PortBCross0_5 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart5.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_5

theorem case3PortBCross0_6 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart6.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_6

theorem case3PortBCross0_7 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_7

theorem case3PortBCross0_8 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_8

theorem case3PortBCross0_9 : ∀ a ∈ (case3BPart0.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross0_9

end Conjectures.Erdos.P931.FourThree
