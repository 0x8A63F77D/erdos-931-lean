module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch9 : case3BBatch 9 = case3BPart9 := by
  change (case3BTable.drop 252).take 28 = case3BPart9
  rw [case3BPartDrop9]
  rfl
#print axioms case3PortBatch9

theorem case3PortBValid252 : case3BEntryCheck case3BEntry252 = true := by decide +kernel
#print axioms case3PortBValid252

theorem case3PortBLocal252 : case3BEntry252 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal252

theorem case3PortBValid253 : case3BEntryCheck case3BEntry253 = true := by decide +kernel
#print axioms case3PortBValid253

theorem case3PortBLocal253 : case3BEntry253 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal253

theorem case3PortBValid254 : case3BEntryCheck case3BEntry254 = true := by decide +kernel
#print axioms case3PortBValid254

theorem case3PortBLocal254 : case3BEntry254 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal254

theorem case3PortBValid255 : case3BEntryCheck case3BEntry255 = true := by decide +kernel
#print axioms case3PortBValid255

theorem case3PortBLocal255 : case3BEntry255 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal255

theorem case3PortBValid256 : case3BEntryCheck case3BEntry256 = true := by decide +kernel
#print axioms case3PortBValid256

theorem case3PortBLocal256 : case3BEntry256 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal256

theorem case3PortBValid257 : case3BEntryCheck case3BEntry257 = true := by decide +kernel
#print axioms case3PortBValid257

theorem case3PortBLocal257 : case3BEntry257 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal257

theorem case3PortBValid258 : case3BEntryCheck case3BEntry258 = true := by decide +kernel
#print axioms case3PortBValid258

theorem case3PortBLocal258 : case3BEntry258 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal258

theorem case3PortBValid259 : case3BEntryCheck case3BEntry259 = true := by decide +kernel
#print axioms case3PortBValid259

theorem case3PortBLocal259 : case3BEntry259 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal259

theorem case3PortBValid260 : case3BEntryCheck case3BEntry260 = true := by decide +kernel
#print axioms case3PortBValid260

theorem case3PortBLocal260 : case3BEntry260 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal260

theorem case3PortBValid261 : case3BEntryCheck case3BEntry261 = true := by decide +kernel
#print axioms case3PortBValid261

theorem case3PortBLocal261 : case3BEntry261 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal261

theorem case3PortBValid262 : case3BEntryCheck case3BEntry262 = true := by decide +kernel
#print axioms case3PortBValid262

theorem case3PortBLocal262 : case3BEntry262 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal262

theorem case3PortBValid263 : case3BEntryCheck case3BEntry263 = true := by decide +kernel
#print axioms case3PortBValid263

theorem case3PortBLocal263 : case3BEntry263 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal263

theorem case3PortBValid264 : case3BEntryCheck case3BEntry264 = true := by decide +kernel
#print axioms case3PortBValid264

theorem case3PortBLocal264 : case3BEntry264 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal264

theorem case3PortBValid265 : case3BEntryCheck case3BEntry265 = true := by decide +kernel
#print axioms case3PortBValid265

theorem case3PortBLocal265 : case3BEntry265 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal265

theorem case3PortBValid266 : case3BEntryCheck case3BEntry266 = true := by decide +kernel
#print axioms case3PortBValid266

theorem case3PortBLocal266 : case3BEntry266 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal266

theorem case3PortBValid267 : case3BEntryCheck case3BEntry267 = true := by decide +kernel
#print axioms case3PortBValid267

theorem case3PortBLocal267 : case3BEntry267 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal267

theorem case3PortBValid268 : case3BEntryCheck case3BEntry268 = true := by decide +kernel
#print axioms case3PortBValid268

theorem case3PortBLocal268 : case3BEntry268 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal268

theorem case3PortBValid269 : case3BEntryCheck case3BEntry269 = true := by decide +kernel
#print axioms case3PortBValid269

theorem case3PortBLocal269 : case3BEntry269 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal269

theorem case3PortBValid270 : case3BEntryCheck case3BEntry270 = true := by decide +kernel
#print axioms case3PortBValid270

theorem case3PortBLocal270 : case3BEntry270 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal270

theorem case3PortBValid271 : case3BEntryCheck case3BEntry271 = true := by decide +kernel
#print axioms case3PortBValid271

theorem case3PortBLocal271 : case3BEntry271 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal271

theorem case3PortBValid272 : case3BEntryCheck case3BEntry272 = true := by decide +kernel
#print axioms case3PortBValid272

theorem case3PortBLocal272 : case3BEntry272 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal272

theorem case3PortBValid273 : case3BEntryCheck case3BEntry273 = true := by decide +kernel
#print axioms case3PortBValid273

theorem case3PortBLocal273 : case3BEntry273 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal273

theorem case3PortBValid274 : case3BEntryCheck case3BEntry274 = true := by decide +kernel
#print axioms case3PortBValid274

theorem case3PortBLocal274 : case3BEntry274 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal274

theorem case3PortBValid275 : case3BEntryCheck case3BEntry275 = true := by decide +kernel
#print axioms case3PortBValid275

theorem case3PortBLocal275 : case3BEntry275 ∈ case3BPart9 := by
  have h := List.getElem_mem (l := case3BPart9) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal275

theorem case3BBatchValid9 : (case3BBatch 9).all case3BEntryCheck = true := by
  rw [case3PortBatch9]
  simp only [case3BPart9, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid252, case3PortBValid253, case3PortBValid254, case3PortBValid255, case3PortBValid256, case3PortBValid257, case3PortBValid258, case3PortBValid259, case3PortBValid260, case3PortBValid261, case3PortBValid262, case3PortBValid263, case3PortBValid264, case3PortBValid265, case3PortBValid266, case3PortBValid267, case3PortBValid268, case3PortBValid269, case3PortBValid270, case3PortBValid271, case3PortBValid272, case3PortBValid273, case3PortBValid274, case3PortBValid275]
#print axioms case3BBatchValid9

theorem case3BKeyBatchNodup9 : (case3BKeyBatch 9).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch9]
  decide +kernel
#print axioms case3BKeyBatchNodup9

end Conjectures.Erdos.P931.FourThree
