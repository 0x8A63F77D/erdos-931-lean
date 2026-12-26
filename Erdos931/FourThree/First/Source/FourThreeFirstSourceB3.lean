module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch3 : firstBBatch 3 = firstBPart3 := by
  change (firstBTable.drop 84).take 28 = firstBPart3
  rw [firstBPartDrop3]
  exact List.take_left' (l₂ := firstBPartTail4) firstBPartLen3
#print axioms firstPortBatch3

theorem firstPortBValid84 : firstBEntryCheck firstBEntry84 = true := by decide +kernel
#print axioms firstPortBValid84

theorem firstPortBLocal84 : firstBEntry84 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal84

theorem firstPortBValid85 : firstBEntryCheck firstBEntry85 = true := by decide +kernel
#print axioms firstPortBValid85

theorem firstPortBLocal85 : firstBEntry85 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal85

theorem firstPortBValid86 : firstBEntryCheck firstBEntry86 = true := by decide +kernel
#print axioms firstPortBValid86

theorem firstPortBLocal86 : firstBEntry86 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal86

theorem firstPortBValid87 : firstBEntryCheck firstBEntry87 = true := by decide +kernel
#print axioms firstPortBValid87

theorem firstPortBLocal87 : firstBEntry87 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal87

theorem firstPortBValid88 : firstBEntryCheck firstBEntry88 = true := by decide +kernel
#print axioms firstPortBValid88

theorem firstPortBLocal88 : firstBEntry88 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal88

theorem firstPortBValid89 : firstBEntryCheck firstBEntry89 = true := by decide +kernel
#print axioms firstPortBValid89

theorem firstPortBLocal89 : firstBEntry89 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal89

theorem firstPortBValid90 : firstBEntryCheck firstBEntry90 = true := by decide +kernel
#print axioms firstPortBValid90

theorem firstPortBLocal90 : firstBEntry90 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal90

theorem firstPortBValid91 : firstBEntryCheck firstBEntry91 = true := by decide +kernel
#print axioms firstPortBValid91

theorem firstPortBLocal91 : firstBEntry91 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal91

theorem firstPortBValid92 : firstBEntryCheck firstBEntry92 = true := by decide +kernel
#print axioms firstPortBValid92

theorem firstPortBLocal92 : firstBEntry92 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal92

theorem firstPortBValid93 : firstBEntryCheck firstBEntry93 = true := by decide +kernel
#print axioms firstPortBValid93

theorem firstPortBLocal93 : firstBEntry93 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal93

theorem firstPortBValid94 : firstBEntryCheck firstBEntry94 = true := by decide +kernel
#print axioms firstPortBValid94

theorem firstPortBLocal94 : firstBEntry94 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal94

theorem firstPortBValid95 : firstBEntryCheck firstBEntry95 = true := by decide +kernel
#print axioms firstPortBValid95

theorem firstPortBLocal95 : firstBEntry95 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal95

theorem firstPortBValid96 : firstBEntryCheck firstBEntry96 = true := by decide +kernel
#print axioms firstPortBValid96

theorem firstPortBLocal96 : firstBEntry96 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal96

theorem firstPortBValid97 : firstBEntryCheck firstBEntry97 = true := by decide +kernel
#print axioms firstPortBValid97

theorem firstPortBLocal97 : firstBEntry97 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal97

theorem firstPortBValid98 : firstBEntryCheck firstBEntry98 = true := by decide +kernel
#print axioms firstPortBValid98

theorem firstPortBLocal98 : firstBEntry98 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal98

theorem firstPortBValid99 : firstBEntryCheck firstBEntry99 = true := by decide +kernel
#print axioms firstPortBValid99

theorem firstPortBLocal99 : firstBEntry99 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal99

theorem firstPortBValid100 : firstBEntryCheck firstBEntry100 = true := by decide +kernel
#print axioms firstPortBValid100

theorem firstPortBLocal100 : firstBEntry100 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal100

theorem firstPortBValid101 : firstBEntryCheck firstBEntry101 = true := by decide +kernel
#print axioms firstPortBValid101

theorem firstPortBLocal101 : firstBEntry101 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal101

theorem firstPortBValid102 : firstBEntryCheck firstBEntry102 = true := by decide +kernel
#print axioms firstPortBValid102

theorem firstPortBLocal102 : firstBEntry102 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal102

theorem firstPortBValid103 : firstBEntryCheck firstBEntry103 = true := by decide +kernel
#print axioms firstPortBValid103

theorem firstPortBLocal103 : firstBEntry103 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal103

theorem firstPortBValid104 : firstBEntryCheck firstBEntry104 = true := by decide +kernel
#print axioms firstPortBValid104

theorem firstPortBLocal104 : firstBEntry104 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal104

theorem firstPortBValid105 : firstBEntryCheck firstBEntry105 = true := by decide +kernel
#print axioms firstPortBValid105

theorem firstPortBLocal105 : firstBEntry105 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal105

theorem firstPortBValid106 : firstBEntryCheck firstBEntry106 = true := by decide +kernel
#print axioms firstPortBValid106

theorem firstPortBLocal106 : firstBEntry106 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal106

theorem firstPortBValid107 : firstBEntryCheck firstBEntry107 = true := by decide +kernel
#print axioms firstPortBValid107

theorem firstPortBLocal107 : firstBEntry107 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal107

theorem firstPortBValid108 : firstBEntryCheck firstBEntry108 = true := by decide +kernel
#print axioms firstPortBValid108

theorem firstPortBLocal108 : firstBEntry108 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal108

theorem firstPortBValid109 : firstBEntryCheck firstBEntry109 = true := by decide +kernel
#print axioms firstPortBValid109

theorem firstPortBLocal109 : firstBEntry109 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal109

theorem firstPortBValid110 : firstBEntryCheck firstBEntry110 = true := by decide +kernel
#print axioms firstPortBValid110

theorem firstPortBLocal110 : firstBEntry110 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal110

theorem firstPortBValid111 : firstBEntryCheck firstBEntry111 = true := by decide +kernel
#print axioms firstPortBValid111

theorem firstPortBLocal111 : firstBEntry111 ∈ firstBPart3 := by
  have h := List.getElem_mem (l := firstBPart3) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal111

theorem firstBBatchValid3 : (firstBBatch 3).all firstBEntryCheck = true := by
  rw [firstPortBatch3]
  simp only [firstBPart3, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid84, firstPortBValid85, firstPortBValid86, firstPortBValid87, firstPortBValid88, firstPortBValid89, firstPortBValid90, firstPortBValid91, firstPortBValid92, firstPortBValid93, firstPortBValid94, firstPortBValid95, firstPortBValid96, firstPortBValid97, firstPortBValid98, firstPortBValid99, firstPortBValid100, firstPortBValid101, firstPortBValid102, firstPortBValid103, firstPortBValid104, firstPortBValid105, firstPortBValid106, firstPortBValid107, firstPortBValid108, firstPortBValid109, firstPortBValid110, firstPortBValid111]
#print axioms firstBBatchValid3

theorem firstBKeyBatchNodup3 : (firstBKeyBatch 3).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch3]
  decide +kernel
#print axioms firstBKeyBatchNodup3

theorem firstPortBCross3_4 : ∀ a ∈ (firstBPart3.map Prod.fst), ∀ b ∈ (firstBPart4.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross3_4

theorem firstPortBCross3_5 : ∀ a ∈ (firstBPart3.map Prod.fst), ∀ b ∈ (firstBPart5.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross3_5

theorem firstPortBCross3_6 : ∀ a ∈ (firstBPart3.map Prod.fst), ∀ b ∈ (firstBPart6.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross3_6

theorem firstPortBCross3_7 : ∀ a ∈ (firstBPart3.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross3_7

end Conjectures.Erdos.P931.FourThree
