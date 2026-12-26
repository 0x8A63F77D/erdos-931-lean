module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch6 : firstBBatch 6 = firstBPart6 := by
  change (firstBTable.drop 168).take 28 = firstBPart6
  rw [firstBPartDrop6]
  exact List.take_left' (l₂ := firstBPartTail7) firstBPartLen6
#print axioms firstPortBatch6

theorem firstPortBValid168 : firstBEntryCheck firstBEntry168 = true := by decide +kernel
#print axioms firstPortBValid168

theorem firstPortBLocal168 : firstBEntry168 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal168

theorem firstPortBValid169 : firstBEntryCheck firstBEntry169 = true := by decide +kernel
#print axioms firstPortBValid169

theorem firstPortBLocal169 : firstBEntry169 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal169

theorem firstPortBValid170 : firstBEntryCheck firstBEntry170 = true := by decide +kernel
#print axioms firstPortBValid170

theorem firstPortBLocal170 : firstBEntry170 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal170

theorem firstPortBValid171 : firstBEntryCheck firstBEntry171 = true := by decide +kernel
#print axioms firstPortBValid171

theorem firstPortBLocal171 : firstBEntry171 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal171

theorem firstPortBValid172 : firstBEntryCheck firstBEntry172 = true := by decide +kernel
#print axioms firstPortBValid172

theorem firstPortBLocal172 : firstBEntry172 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal172

theorem firstPortBValid173 : firstBEntryCheck firstBEntry173 = true := by decide +kernel
#print axioms firstPortBValid173

theorem firstPortBLocal173 : firstBEntry173 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal173

theorem firstPortBValid174 : firstBEntryCheck firstBEntry174 = true := by decide +kernel
#print axioms firstPortBValid174

theorem firstPortBLocal174 : firstBEntry174 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal174

theorem firstPortBValid175 : firstBEntryCheck firstBEntry175 = true := by decide +kernel
#print axioms firstPortBValid175

theorem firstPortBLocal175 : firstBEntry175 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal175

theorem firstPortBValid176 : firstBEntryCheck firstBEntry176 = true := by decide +kernel
#print axioms firstPortBValid176

theorem firstPortBLocal176 : firstBEntry176 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal176

theorem firstPortBValid177 : firstBEntryCheck firstBEntry177 = true := by decide +kernel
#print axioms firstPortBValid177

theorem firstPortBLocal177 : firstBEntry177 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal177

theorem firstPortBValid178 : firstBEntryCheck firstBEntry178 = true := by decide +kernel
#print axioms firstPortBValid178

theorem firstPortBLocal178 : firstBEntry178 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal178

theorem firstPortBValid179 : firstBEntryCheck firstBEntry179 = true := by decide +kernel
#print axioms firstPortBValid179

theorem firstPortBLocal179 : firstBEntry179 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal179

theorem firstPortBValid180 : firstBEntryCheck firstBEntry180 = true := by decide +kernel
#print axioms firstPortBValid180

theorem firstPortBLocal180 : firstBEntry180 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal180

theorem firstPortBValid181 : firstBEntryCheck firstBEntry181 = true := by decide +kernel
#print axioms firstPortBValid181

theorem firstPortBLocal181 : firstBEntry181 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal181

theorem firstPortBValid182 : firstBEntryCheck firstBEntry182 = true := by decide +kernel
#print axioms firstPortBValid182

theorem firstPortBLocal182 : firstBEntry182 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal182

theorem firstPortBValid183 : firstBEntryCheck firstBEntry183 = true := by decide +kernel
#print axioms firstPortBValid183

theorem firstPortBLocal183 : firstBEntry183 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal183

theorem firstPortBValid184 : firstBEntryCheck firstBEntry184 = true := by decide +kernel
#print axioms firstPortBValid184

theorem firstPortBLocal184 : firstBEntry184 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal184

theorem firstPortBValid185 : firstBEntryCheck firstBEntry185 = true := by decide +kernel
#print axioms firstPortBValid185

theorem firstPortBLocal185 : firstBEntry185 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal185

theorem firstPortBValid186 : firstBEntryCheck firstBEntry186 = true := by decide +kernel
#print axioms firstPortBValid186

theorem firstPortBLocal186 : firstBEntry186 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal186

theorem firstPortBValid187 : firstBEntryCheck firstBEntry187 = true := by decide +kernel
#print axioms firstPortBValid187

theorem firstPortBLocal187 : firstBEntry187 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal187

theorem firstPortBValid188 : firstBEntryCheck firstBEntry188 = true := by decide +kernel
#print axioms firstPortBValid188

theorem firstPortBLocal188 : firstBEntry188 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal188

theorem firstPortBValid189 : firstBEntryCheck firstBEntry189 = true := by decide +kernel
#print axioms firstPortBValid189

theorem firstPortBLocal189 : firstBEntry189 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal189

theorem firstPortBValid190 : firstBEntryCheck firstBEntry190 = true := by decide +kernel
#print axioms firstPortBValid190

theorem firstPortBLocal190 : firstBEntry190 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal190

theorem firstPortBValid191 : firstBEntryCheck firstBEntry191 = true := by decide +kernel
#print axioms firstPortBValid191

theorem firstPortBLocal191 : firstBEntry191 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal191

theorem firstPortBValid192 : firstBEntryCheck firstBEntry192 = true := by decide +kernel
#print axioms firstPortBValid192

theorem firstPortBLocal192 : firstBEntry192 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal192

theorem firstPortBValid193 : firstBEntryCheck firstBEntry193 = true := by decide +kernel
#print axioms firstPortBValid193

theorem firstPortBLocal193 : firstBEntry193 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal193

theorem firstPortBValid194 : firstBEntryCheck firstBEntry194 = true := by decide +kernel
#print axioms firstPortBValid194

theorem firstPortBLocal194 : firstBEntry194 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal194

theorem firstPortBValid195 : firstBEntryCheck firstBEntry195 = true := by decide +kernel
#print axioms firstPortBValid195

theorem firstPortBLocal195 : firstBEntry195 ∈ firstBPart6 := by
  have h := List.getElem_mem (l := firstBPart6) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal195

theorem firstBBatchValid6 : (firstBBatch 6).all firstBEntryCheck = true := by
  rw [firstPortBatch6]
  simp only [firstBPart6, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid168, firstPortBValid169, firstPortBValid170, firstPortBValid171, firstPortBValid172, firstPortBValid173, firstPortBValid174, firstPortBValid175, firstPortBValid176, firstPortBValid177, firstPortBValid178, firstPortBValid179, firstPortBValid180, firstPortBValid181, firstPortBValid182, firstPortBValid183, firstPortBValid184, firstPortBValid185, firstPortBValid186, firstPortBValid187, firstPortBValid188, firstPortBValid189, firstPortBValid190, firstPortBValid191, firstPortBValid192, firstPortBValid193, firstPortBValid194, firstPortBValid195]
#print axioms firstBBatchValid6

theorem firstBKeyBatchNodup6 : (firstBKeyBatch 6).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch6]
  decide +kernel
#print axioms firstBKeyBatchNodup6

theorem firstPortBCross6_7 : ∀ a ∈ (firstBPart6.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross6_7

end Conjectures.Erdos.P931.FourThree
