module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch7 : firstBBatch 7 = firstBPart7 := by
  change (firstBTable.drop 196).take 28 = firstBPart7
  rw [firstBPartDrop7]
  rfl
#print axioms firstPortBatch7

theorem firstPortBValid196 : firstBEntryCheck firstBEntry196 = true := by decide +kernel
#print axioms firstPortBValid196

theorem firstPortBLocal196 : firstBEntry196 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal196

theorem firstPortBValid197 : firstBEntryCheck firstBEntry197 = true := by decide +kernel
#print axioms firstPortBValid197

theorem firstPortBLocal197 : firstBEntry197 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal197

theorem firstPortBValid198 : firstBEntryCheck firstBEntry198 = true := by decide +kernel
#print axioms firstPortBValid198

theorem firstPortBLocal198 : firstBEntry198 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal198

theorem firstPortBValid199 : firstBEntryCheck firstBEntry199 = true := by decide +kernel
#print axioms firstPortBValid199

theorem firstPortBLocal199 : firstBEntry199 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal199

theorem firstPortBValid200 : firstBEntryCheck firstBEntry200 = true := by decide +kernel
#print axioms firstPortBValid200

theorem firstPortBLocal200 : firstBEntry200 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal200

theorem firstPortBValid201 : firstBEntryCheck firstBEntry201 = true := by decide +kernel
#print axioms firstPortBValid201

theorem firstPortBLocal201 : firstBEntry201 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal201

theorem firstPortBValid202 : firstBEntryCheck firstBEntry202 = true := by decide +kernel
#print axioms firstPortBValid202

theorem firstPortBLocal202 : firstBEntry202 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal202

theorem firstPortBValid203 : firstBEntryCheck firstBEntry203 = true := by decide +kernel
#print axioms firstPortBValid203

theorem firstPortBLocal203 : firstBEntry203 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal203

theorem firstPortBValid204 : firstBEntryCheck firstBEntry204 = true := by decide +kernel
#print axioms firstPortBValid204

theorem firstPortBLocal204 : firstBEntry204 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal204

theorem firstPortBValid205 : firstBEntryCheck firstBEntry205 = true := by decide +kernel
#print axioms firstPortBValid205

theorem firstPortBLocal205 : firstBEntry205 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal205

theorem firstPortBValid206 : firstBEntryCheck firstBEntry206 = true := by decide +kernel
#print axioms firstPortBValid206

theorem firstPortBLocal206 : firstBEntry206 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal206

theorem firstPortBValid207 : firstBEntryCheck firstBEntry207 = true := by decide +kernel
#print axioms firstPortBValid207

theorem firstPortBLocal207 : firstBEntry207 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal207

theorem firstPortBValid208 : firstBEntryCheck firstBEntry208 = true := by decide +kernel
#print axioms firstPortBValid208

theorem firstPortBLocal208 : firstBEntry208 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal208

theorem firstPortBValid209 : firstBEntryCheck firstBEntry209 = true := by decide +kernel
#print axioms firstPortBValid209

theorem firstPortBLocal209 : firstBEntry209 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal209

theorem firstPortBValid210 : firstBEntryCheck firstBEntry210 = true := by decide +kernel
#print axioms firstPortBValid210

theorem firstPortBLocal210 : firstBEntry210 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal210

theorem firstPortBValid211 : firstBEntryCheck firstBEntry211 = true := by decide +kernel
#print axioms firstPortBValid211

theorem firstPortBLocal211 : firstBEntry211 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal211

theorem firstPortBValid212 : firstBEntryCheck firstBEntry212 = true := by decide +kernel
#print axioms firstPortBValid212

theorem firstPortBLocal212 : firstBEntry212 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal212

theorem firstPortBValid213 : firstBEntryCheck firstBEntry213 = true := by decide +kernel
#print axioms firstPortBValid213

theorem firstPortBLocal213 : firstBEntry213 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal213

theorem firstPortBValid214 : firstBEntryCheck firstBEntry214 = true := by decide +kernel
#print axioms firstPortBValid214

theorem firstPortBLocal214 : firstBEntry214 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal214

theorem firstPortBValid215 : firstBEntryCheck firstBEntry215 = true := by decide +kernel
#print axioms firstPortBValid215

theorem firstPortBLocal215 : firstBEntry215 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal215

theorem firstPortBValid216 : firstBEntryCheck firstBEntry216 = true := by decide +kernel
#print axioms firstPortBValid216

theorem firstPortBLocal216 : firstBEntry216 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal216

theorem firstPortBValid217 : firstBEntryCheck firstBEntry217 = true := by decide +kernel
#print axioms firstPortBValid217

theorem firstPortBLocal217 : firstBEntry217 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal217

theorem firstPortBValid218 : firstBEntryCheck firstBEntry218 = true := by decide +kernel
#print axioms firstPortBValid218

theorem firstPortBLocal218 : firstBEntry218 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal218

theorem firstPortBValid219 : firstBEntryCheck firstBEntry219 = true := by decide +kernel
#print axioms firstPortBValid219

theorem firstPortBLocal219 : firstBEntry219 ∈ firstBPart7 := by
  have h := List.getElem_mem (l := firstBPart7) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal219

theorem firstBBatchValid7 : (firstBBatch 7).all firstBEntryCheck = true := by
  rw [firstPortBatch7]
  simp only [firstBPart7, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid196, firstPortBValid197, firstPortBValid198, firstPortBValid199, firstPortBValid200, firstPortBValid201, firstPortBValid202, firstPortBValid203, firstPortBValid204, firstPortBValid205, firstPortBValid206, firstPortBValid207, firstPortBValid208, firstPortBValid209, firstPortBValid210, firstPortBValid211, firstPortBValid212, firstPortBValid213, firstPortBValid214, firstPortBValid215, firstPortBValid216, firstPortBValid217, firstPortBValid218, firstPortBValid219]
#print axioms firstBBatchValid7

theorem firstBKeyBatchNodup7 : (firstBKeyBatch 7).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch7]
  decide +kernel
#print axioms firstBKeyBatchNodup7

end Conjectures.Erdos.P931.FourThree
