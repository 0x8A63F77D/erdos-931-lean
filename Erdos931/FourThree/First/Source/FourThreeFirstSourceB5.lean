module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch5 : firstBBatch 5 = firstBPart5 := by
  change (firstBTable.drop 140).take 28 = firstBPart5
  rw [firstBPartDrop5]
  exact List.take_left' (l₂ := firstBPartTail6) firstBPartLen5
#print axioms firstPortBatch5

theorem firstPortBValid140 : firstBEntryCheck firstBEntry140 = true := by decide +kernel
#print axioms firstPortBValid140

theorem firstPortBLocal140 : firstBEntry140 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal140

theorem firstPortBValid141 : firstBEntryCheck firstBEntry141 = true := by decide +kernel
#print axioms firstPortBValid141

theorem firstPortBLocal141 : firstBEntry141 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal141

theorem firstPortBValid142 : firstBEntryCheck firstBEntry142 = true := by decide +kernel
#print axioms firstPortBValid142

theorem firstPortBLocal142 : firstBEntry142 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal142

theorem firstPortBValid143 : firstBEntryCheck firstBEntry143 = true := by decide +kernel
#print axioms firstPortBValid143

theorem firstPortBLocal143 : firstBEntry143 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal143

theorem firstPortBValid144 : firstBEntryCheck firstBEntry144 = true := by decide +kernel
#print axioms firstPortBValid144

theorem firstPortBLocal144 : firstBEntry144 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal144

theorem firstPortBValid145 : firstBEntryCheck firstBEntry145 = true := by decide +kernel
#print axioms firstPortBValid145

theorem firstPortBLocal145 : firstBEntry145 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal145

theorem firstPortBValid146 : firstBEntryCheck firstBEntry146 = true := by decide +kernel
#print axioms firstPortBValid146

theorem firstPortBLocal146 : firstBEntry146 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal146

theorem firstPortBValid147 : firstBEntryCheck firstBEntry147 = true := by decide +kernel
#print axioms firstPortBValid147

theorem firstPortBLocal147 : firstBEntry147 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal147

theorem firstPortBValid148 : firstBEntryCheck firstBEntry148 = true := by decide +kernel
#print axioms firstPortBValid148

theorem firstPortBLocal148 : firstBEntry148 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal148

theorem firstPortBValid149 : firstBEntryCheck firstBEntry149 = true := by decide +kernel
#print axioms firstPortBValid149

theorem firstPortBLocal149 : firstBEntry149 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal149

theorem firstPortBValid150 : firstBEntryCheck firstBEntry150 = true := by decide +kernel
#print axioms firstPortBValid150

theorem firstPortBLocal150 : firstBEntry150 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal150

theorem firstPortBValid151 : firstBEntryCheck firstBEntry151 = true := by decide +kernel
#print axioms firstPortBValid151

theorem firstPortBLocal151 : firstBEntry151 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal151

theorem firstPortBValid152 : firstBEntryCheck firstBEntry152 = true := by decide +kernel
#print axioms firstPortBValid152

theorem firstPortBLocal152 : firstBEntry152 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal152

theorem firstPortBValid153 : firstBEntryCheck firstBEntry153 = true := by decide +kernel
#print axioms firstPortBValid153

theorem firstPortBLocal153 : firstBEntry153 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal153

theorem firstPortBValid154 : firstBEntryCheck firstBEntry154 = true := by decide +kernel
#print axioms firstPortBValid154

theorem firstPortBLocal154 : firstBEntry154 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal154

theorem firstPortBValid155 : firstBEntryCheck firstBEntry155 = true := by decide +kernel
#print axioms firstPortBValid155

theorem firstPortBLocal155 : firstBEntry155 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal155

theorem firstPortBValid156 : firstBEntryCheck firstBEntry156 = true := by decide +kernel
#print axioms firstPortBValid156

theorem firstPortBLocal156 : firstBEntry156 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal156

theorem firstPortBValid157 : firstBEntryCheck firstBEntry157 = true := by decide +kernel
#print axioms firstPortBValid157

theorem firstPortBLocal157 : firstBEntry157 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal157

theorem firstPortBValid158 : firstBEntryCheck firstBEntry158 = true := by decide +kernel
#print axioms firstPortBValid158

theorem firstPortBLocal158 : firstBEntry158 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal158

theorem firstPortBValid159 : firstBEntryCheck firstBEntry159 = true := by decide +kernel
#print axioms firstPortBValid159

theorem firstPortBLocal159 : firstBEntry159 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal159

theorem firstPortBValid160 : firstBEntryCheck firstBEntry160 = true := by decide +kernel
#print axioms firstPortBValid160

theorem firstPortBLocal160 : firstBEntry160 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal160

theorem firstPortBValid161 : firstBEntryCheck firstBEntry161 = true := by decide +kernel
#print axioms firstPortBValid161

theorem firstPortBLocal161 : firstBEntry161 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal161

theorem firstPortBValid162 : firstBEntryCheck firstBEntry162 = true := by decide +kernel
#print axioms firstPortBValid162

theorem firstPortBLocal162 : firstBEntry162 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal162

theorem firstPortBValid163 : firstBEntryCheck firstBEntry163 = true := by decide +kernel
#print axioms firstPortBValid163

theorem firstPortBLocal163 : firstBEntry163 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal163

theorem firstPortBValid164 : firstBEntryCheck firstBEntry164 = true := by decide +kernel
#print axioms firstPortBValid164

theorem firstPortBLocal164 : firstBEntry164 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal164

theorem firstPortBValid165 : firstBEntryCheck firstBEntry165 = true := by decide +kernel
#print axioms firstPortBValid165

theorem firstPortBLocal165 : firstBEntry165 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal165

theorem firstPortBValid166 : firstBEntryCheck firstBEntry166 = true := by decide +kernel
#print axioms firstPortBValid166

theorem firstPortBLocal166 : firstBEntry166 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal166

theorem firstPortBValid167 : firstBEntryCheck firstBEntry167 = true := by decide +kernel
#print axioms firstPortBValid167

theorem firstPortBLocal167 : firstBEntry167 ∈ firstBPart5 := by
  have h := List.getElem_mem (l := firstBPart5) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal167

theorem firstBBatchValid5 : (firstBBatch 5).all firstBEntryCheck = true := by
  rw [firstPortBatch5]
  simp only [firstBPart5, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid140, firstPortBValid141, firstPortBValid142, firstPortBValid143, firstPortBValid144, firstPortBValid145, firstPortBValid146, firstPortBValid147, firstPortBValid148, firstPortBValid149, firstPortBValid150, firstPortBValid151, firstPortBValid152, firstPortBValid153, firstPortBValid154, firstPortBValid155, firstPortBValid156, firstPortBValid157, firstPortBValid158, firstPortBValid159, firstPortBValid160, firstPortBValid161, firstPortBValid162, firstPortBValid163, firstPortBValid164, firstPortBValid165, firstPortBValid166, firstPortBValid167]
#print axioms firstBBatchValid5

theorem firstBKeyBatchNodup5 : (firstBKeyBatch 5).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch5]
  decide +kernel
#print axioms firstBKeyBatchNodup5

theorem firstPortBCross5_6 : ∀ a ∈ (firstBPart5.map Prod.fst), ∀ b ∈ (firstBPart6.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross5_6

theorem firstPortBCross5_7 : ∀ a ∈ (firstBPart5.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross5_7

end Conjectures.Erdos.P931.FourThree
