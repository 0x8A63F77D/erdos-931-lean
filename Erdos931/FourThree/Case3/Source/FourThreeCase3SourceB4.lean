module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch4 : case3BBatch 4 = case3BPart4 := by
  change (case3BTable.drop 112).take 28 = case3BPart4
  rw [case3BPartDrop4]
  exact List.take_left' (l₂ := case3BPartTail5) case3BPartLen4
#print axioms case3PortBatch4

theorem case3PortBValid112 : case3BEntryCheck case3BEntry112 = true := by decide +kernel
#print axioms case3PortBValid112

theorem case3PortBLocal112 : case3BEntry112 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal112

theorem case3PortBValid113 : case3BEntryCheck case3BEntry113 = true := by decide +kernel
#print axioms case3PortBValid113

theorem case3PortBLocal113 : case3BEntry113 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal113

theorem case3PortBValid114 : case3BEntryCheck case3BEntry114 = true := by decide +kernel
#print axioms case3PortBValid114

theorem case3PortBLocal114 : case3BEntry114 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal114

theorem case3PortBValid115 : case3BEntryCheck case3BEntry115 = true := by decide +kernel
#print axioms case3PortBValid115

theorem case3PortBLocal115 : case3BEntry115 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal115

theorem case3PortBValid116 : case3BEntryCheck case3BEntry116 = true := by decide +kernel
#print axioms case3PortBValid116

theorem case3PortBLocal116 : case3BEntry116 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal116

theorem case3PortBValid117 : case3BEntryCheck case3BEntry117 = true := by decide +kernel
#print axioms case3PortBValid117

theorem case3PortBLocal117 : case3BEntry117 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal117

theorem case3PortBValid118 : case3BEntryCheck case3BEntry118 = true := by decide +kernel
#print axioms case3PortBValid118

theorem case3PortBLocal118 : case3BEntry118 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal118

theorem case3PortBValid119 : case3BEntryCheck case3BEntry119 = true := by decide +kernel
#print axioms case3PortBValid119

theorem case3PortBLocal119 : case3BEntry119 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal119

theorem case3PortBValid120 : case3BEntryCheck case3BEntry120 = true := by decide +kernel
#print axioms case3PortBValid120

theorem case3PortBLocal120 : case3BEntry120 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal120

theorem case3PortBValid121 : case3BEntryCheck case3BEntry121 = true := by decide +kernel
#print axioms case3PortBValid121

theorem case3PortBLocal121 : case3BEntry121 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal121

theorem case3PortBValid122 : case3BEntryCheck case3BEntry122 = true := by decide +kernel
#print axioms case3PortBValid122

theorem case3PortBLocal122 : case3BEntry122 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal122

theorem case3PortBValid123 : case3BEntryCheck case3BEntry123 = true := by decide +kernel
#print axioms case3PortBValid123

theorem case3PortBLocal123 : case3BEntry123 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal123

theorem case3PortBValid124 : case3BEntryCheck case3BEntry124 = true := by decide +kernel
#print axioms case3PortBValid124

theorem case3PortBLocal124 : case3BEntry124 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal124

theorem case3PortBValid125 : case3BEntryCheck case3BEntry125 = true := by decide +kernel
#print axioms case3PortBValid125

theorem case3PortBLocal125 : case3BEntry125 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal125

theorem case3PortBValid126 : case3BEntryCheck case3BEntry126 = true := by decide +kernel
#print axioms case3PortBValid126

theorem case3PortBLocal126 : case3BEntry126 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal126

theorem case3PortBValid127 : case3BEntryCheck case3BEntry127 = true := by decide +kernel
#print axioms case3PortBValid127

theorem case3PortBLocal127 : case3BEntry127 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal127

theorem case3PortBValid128 : case3BEntryCheck case3BEntry128 = true := by decide +kernel
#print axioms case3PortBValid128

theorem case3PortBLocal128 : case3BEntry128 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal128

theorem case3PortBValid129 : case3BEntryCheck case3BEntry129 = true := by decide +kernel
#print axioms case3PortBValid129

theorem case3PortBLocal129 : case3BEntry129 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal129

theorem case3PortBValid130 : case3BEntryCheck case3BEntry130 = true := by decide +kernel
#print axioms case3PortBValid130

theorem case3PortBLocal130 : case3BEntry130 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal130

theorem case3PortBValid131 : case3BEntryCheck case3BEntry131 = true := by decide +kernel
#print axioms case3PortBValid131

theorem case3PortBLocal131 : case3BEntry131 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal131

theorem case3PortBValid132 : case3BEntryCheck case3BEntry132 = true := by decide +kernel
#print axioms case3PortBValid132

theorem case3PortBLocal132 : case3BEntry132 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal132

theorem case3PortBValid133 : case3BEntryCheck case3BEntry133 = true := by decide +kernel
#print axioms case3PortBValid133

theorem case3PortBLocal133 : case3BEntry133 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal133

theorem case3PortBValid134 : case3BEntryCheck case3BEntry134 = true := by decide +kernel
#print axioms case3PortBValid134

theorem case3PortBLocal134 : case3BEntry134 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal134

theorem case3PortBValid135 : case3BEntryCheck case3BEntry135 = true := by decide +kernel
#print axioms case3PortBValid135

theorem case3PortBLocal135 : case3BEntry135 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal135

theorem case3PortBValid136 : case3BEntryCheck case3BEntry136 = true := by decide +kernel
#print axioms case3PortBValid136

theorem case3PortBLocal136 : case3BEntry136 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal136

theorem case3PortBValid137 : case3BEntryCheck case3BEntry137 = true := by decide +kernel
#print axioms case3PortBValid137

theorem case3PortBLocal137 : case3BEntry137 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal137

theorem case3PortBValid138 : case3BEntryCheck case3BEntry138 = true := by decide +kernel
#print axioms case3PortBValid138

theorem case3PortBLocal138 : case3BEntry138 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal138

theorem case3PortBValid139 : case3BEntryCheck case3BEntry139 = true := by decide +kernel
#print axioms case3PortBValid139

theorem case3PortBLocal139 : case3BEntry139 ∈ case3BPart4 := by
  have h := List.getElem_mem (l := case3BPart4) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal139

theorem case3BBatchValid4 : (case3BBatch 4).all case3BEntryCheck = true := by
  rw [case3PortBatch4]
  simp only [case3BPart4, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid112, case3PortBValid113, case3PortBValid114, case3PortBValid115, case3PortBValid116, case3PortBValid117, case3PortBValid118, case3PortBValid119, case3PortBValid120, case3PortBValid121, case3PortBValid122, case3PortBValid123, case3PortBValid124, case3PortBValid125, case3PortBValid126, case3PortBValid127, case3PortBValid128, case3PortBValid129, case3PortBValid130, case3PortBValid131, case3PortBValid132, case3PortBValid133, case3PortBValid134, case3PortBValid135, case3PortBValid136, case3PortBValid137, case3PortBValid138, case3PortBValid139]
#print axioms case3BBatchValid4

theorem case3BKeyBatchNodup4 : (case3BKeyBatch 4).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch4]
  decide +kernel
#print axioms case3BKeyBatchNodup4

theorem case3PortBCross4_5 : ∀ a ∈ (case3BPart4.map Prod.fst), ∀ b ∈ (case3BPart5.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross4_5

theorem case3PortBCross4_6 : ∀ a ∈ (case3BPart4.map Prod.fst), ∀ b ∈ (case3BPart6.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross4_6

theorem case3PortBCross4_7 : ∀ a ∈ (case3BPart4.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross4_7

theorem case3PortBCross4_8 : ∀ a ∈ (case3BPart4.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross4_8

theorem case3PortBCross4_9 : ∀ a ∈ (case3BPart4.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross4_9

end Conjectures.Erdos.P931.FourThree
