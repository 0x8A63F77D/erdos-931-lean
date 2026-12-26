module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch4 : firstBBatch 4 = firstBPart4 := by
  change (firstBTable.drop 112).take 28 = firstBPart4
  rw [firstBPartDrop4]
  exact List.take_left' (l₂ := firstBPartTail5) firstBPartLen4
#print axioms firstPortBatch4

theorem firstPortBValid112 : firstBEntryCheck firstBEntry112 = true := by decide +kernel
#print axioms firstPortBValid112

theorem firstPortBLocal112 : firstBEntry112 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal112

theorem firstPortBValid113 : firstBEntryCheck firstBEntry113 = true := by decide +kernel
#print axioms firstPortBValid113

theorem firstPortBLocal113 : firstBEntry113 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal113

theorem firstPortBValid114 : firstBEntryCheck firstBEntry114 = true := by decide +kernel
#print axioms firstPortBValid114

theorem firstPortBLocal114 : firstBEntry114 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal114

theorem firstPortBValid115 : firstBEntryCheck firstBEntry115 = true := by decide +kernel
#print axioms firstPortBValid115

theorem firstPortBLocal115 : firstBEntry115 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal115

theorem firstPortBValid116 : firstBEntryCheck firstBEntry116 = true := by decide +kernel
#print axioms firstPortBValid116

theorem firstPortBLocal116 : firstBEntry116 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal116

theorem firstPortBValid117 : firstBEntryCheck firstBEntry117 = true := by decide +kernel
#print axioms firstPortBValid117

theorem firstPortBLocal117 : firstBEntry117 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal117

theorem firstPortBValid118 : firstBEntryCheck firstBEntry118 = true := by decide +kernel
#print axioms firstPortBValid118

theorem firstPortBLocal118 : firstBEntry118 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal118

theorem firstPortBValid119 : firstBEntryCheck firstBEntry119 = true := by decide +kernel
#print axioms firstPortBValid119

theorem firstPortBLocal119 : firstBEntry119 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal119

theorem firstPortBValid120 : firstBEntryCheck firstBEntry120 = true := by decide +kernel
#print axioms firstPortBValid120

theorem firstPortBLocal120 : firstBEntry120 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal120

theorem firstPortBValid121 : firstBEntryCheck firstBEntry121 = true := by decide +kernel
#print axioms firstPortBValid121

theorem firstPortBLocal121 : firstBEntry121 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal121

theorem firstPortBValid122 : firstBEntryCheck firstBEntry122 = true := by decide +kernel
#print axioms firstPortBValid122

theorem firstPortBLocal122 : firstBEntry122 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal122

theorem firstPortBValid123 : firstBEntryCheck firstBEntry123 = true := by decide +kernel
#print axioms firstPortBValid123

theorem firstPortBLocal123 : firstBEntry123 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal123

theorem firstPortBValid124 : firstBEntryCheck firstBEntry124 = true := by decide +kernel
#print axioms firstPortBValid124

theorem firstPortBLocal124 : firstBEntry124 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal124

theorem firstPortBValid125 : firstBEntryCheck firstBEntry125 = true := by decide +kernel
#print axioms firstPortBValid125

theorem firstPortBLocal125 : firstBEntry125 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal125

theorem firstPortBValid126 : firstBEntryCheck firstBEntry126 = true := by decide +kernel
#print axioms firstPortBValid126

theorem firstPortBLocal126 : firstBEntry126 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal126

theorem firstPortBValid127 : firstBEntryCheck firstBEntry127 = true := by decide +kernel
#print axioms firstPortBValid127

theorem firstPortBLocal127 : firstBEntry127 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal127

theorem firstPortBValid128 : firstBEntryCheck firstBEntry128 = true := by decide +kernel
#print axioms firstPortBValid128

theorem firstPortBLocal128 : firstBEntry128 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal128

theorem firstPortBValid129 : firstBEntryCheck firstBEntry129 = true := by decide +kernel
#print axioms firstPortBValid129

theorem firstPortBLocal129 : firstBEntry129 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal129

theorem firstPortBValid130 : firstBEntryCheck firstBEntry130 = true := by decide +kernel
#print axioms firstPortBValid130

theorem firstPortBLocal130 : firstBEntry130 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal130

theorem firstPortBValid131 : firstBEntryCheck firstBEntry131 = true := by decide +kernel
#print axioms firstPortBValid131

theorem firstPortBLocal131 : firstBEntry131 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal131

theorem firstPortBValid132 : firstBEntryCheck firstBEntry132 = true := by decide +kernel
#print axioms firstPortBValid132

theorem firstPortBLocal132 : firstBEntry132 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal132

theorem firstPortBValid133 : firstBEntryCheck firstBEntry133 = true := by decide +kernel
#print axioms firstPortBValid133

theorem firstPortBLocal133 : firstBEntry133 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal133

theorem firstPortBValid134 : firstBEntryCheck firstBEntry134 = true := by decide +kernel
#print axioms firstPortBValid134

theorem firstPortBLocal134 : firstBEntry134 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal134

theorem firstPortBValid135 : firstBEntryCheck firstBEntry135 = true := by decide +kernel
#print axioms firstPortBValid135

theorem firstPortBLocal135 : firstBEntry135 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal135

theorem firstPortBValid136 : firstBEntryCheck firstBEntry136 = true := by decide +kernel
#print axioms firstPortBValid136

theorem firstPortBLocal136 : firstBEntry136 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal136

theorem firstPortBValid137 : firstBEntryCheck firstBEntry137 = true := by decide +kernel
#print axioms firstPortBValid137

theorem firstPortBLocal137 : firstBEntry137 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal137

theorem firstPortBValid138 : firstBEntryCheck firstBEntry138 = true := by decide +kernel
#print axioms firstPortBValid138

theorem firstPortBLocal138 : firstBEntry138 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal138

theorem firstPortBValid139 : firstBEntryCheck firstBEntry139 = true := by decide +kernel
#print axioms firstPortBValid139

theorem firstPortBLocal139 : firstBEntry139 ∈ firstBPart4 := by
  have h := List.getElem_mem (l := firstBPart4) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal139

theorem firstBBatchValid4 : (firstBBatch 4).all firstBEntryCheck = true := by
  rw [firstPortBatch4]
  simp only [firstBPart4, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid112, firstPortBValid113, firstPortBValid114, firstPortBValid115, firstPortBValid116, firstPortBValid117, firstPortBValid118, firstPortBValid119, firstPortBValid120, firstPortBValid121, firstPortBValid122, firstPortBValid123, firstPortBValid124, firstPortBValid125, firstPortBValid126, firstPortBValid127, firstPortBValid128, firstPortBValid129, firstPortBValid130, firstPortBValid131, firstPortBValid132, firstPortBValid133, firstPortBValid134, firstPortBValid135, firstPortBValid136, firstPortBValid137, firstPortBValid138, firstPortBValid139]
#print axioms firstBBatchValid4

theorem firstBKeyBatchNodup4 : (firstBKeyBatch 4).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch4]
  decide +kernel
#print axioms firstBKeyBatchNodup4

theorem firstPortBCross4_5 : ∀ a ∈ (firstBPart4.map Prod.fst), ∀ b ∈ (firstBPart5.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross4_5

theorem firstPortBCross4_6 : ∀ a ∈ (firstBPart4.map Prod.fst), ∀ b ∈ (firstBPart6.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross4_6

theorem firstPortBCross4_7 : ∀ a ∈ (firstBPart4.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross4_7

end Conjectures.Erdos.P931.FourThree
