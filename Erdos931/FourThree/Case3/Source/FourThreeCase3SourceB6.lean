module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch6 : case3BBatch 6 = case3BPart6 := by
  change (case3BTable.drop 168).take 28 = case3BPart6
  rw [case3BPartDrop6]
  exact List.take_left' (l₂ := case3BPartTail7) case3BPartLen6
#print axioms case3PortBatch6

theorem case3PortBValid168 : case3BEntryCheck case3BEntry168 = true := by decide +kernel
#print axioms case3PortBValid168

theorem case3PortBLocal168 : case3BEntry168 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal168

theorem case3PortBValid169 : case3BEntryCheck case3BEntry169 = true := by decide +kernel
#print axioms case3PortBValid169

theorem case3PortBLocal169 : case3BEntry169 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal169

theorem case3PortBValid170 : case3BEntryCheck case3BEntry170 = true := by decide +kernel
#print axioms case3PortBValid170

theorem case3PortBLocal170 : case3BEntry170 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal170

theorem case3PortBValid171 : case3BEntryCheck case3BEntry171 = true := by decide +kernel
#print axioms case3PortBValid171

theorem case3PortBLocal171 : case3BEntry171 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal171

theorem case3PortBValid172 : case3BEntryCheck case3BEntry172 = true := by decide +kernel
#print axioms case3PortBValid172

theorem case3PortBLocal172 : case3BEntry172 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal172

theorem case3PortBValid173 : case3BEntryCheck case3BEntry173 = true := by decide +kernel
#print axioms case3PortBValid173

theorem case3PortBLocal173 : case3BEntry173 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal173

theorem case3PortBValid174 : case3BEntryCheck case3BEntry174 = true := by decide +kernel
#print axioms case3PortBValid174

theorem case3PortBLocal174 : case3BEntry174 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal174

theorem case3PortBValid175 : case3BEntryCheck case3BEntry175 = true := by decide +kernel
#print axioms case3PortBValid175

theorem case3PortBLocal175 : case3BEntry175 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal175

theorem case3PortBValid176 : case3BEntryCheck case3BEntry176 = true := by decide +kernel
#print axioms case3PortBValid176

theorem case3PortBLocal176 : case3BEntry176 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal176

theorem case3PortBValid177 : case3BEntryCheck case3BEntry177 = true := by decide +kernel
#print axioms case3PortBValid177

theorem case3PortBLocal177 : case3BEntry177 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal177

theorem case3PortBValid178 : case3BEntryCheck case3BEntry178 = true := by decide +kernel
#print axioms case3PortBValid178

theorem case3PortBLocal178 : case3BEntry178 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal178

theorem case3PortBValid179 : case3BEntryCheck case3BEntry179 = true := by decide +kernel
#print axioms case3PortBValid179

theorem case3PortBLocal179 : case3BEntry179 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal179

theorem case3PortBValid180 : case3BEntryCheck case3BEntry180 = true := by decide +kernel
#print axioms case3PortBValid180

theorem case3PortBLocal180 : case3BEntry180 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal180

theorem case3PortBValid181 : case3BEntryCheck case3BEntry181 = true := by decide +kernel
#print axioms case3PortBValid181

theorem case3PortBLocal181 : case3BEntry181 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal181

theorem case3PortBValid182 : case3BEntryCheck case3BEntry182 = true := by decide +kernel
#print axioms case3PortBValid182

theorem case3PortBLocal182 : case3BEntry182 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal182

theorem case3PortBValid183 : case3BEntryCheck case3BEntry183 = true := by decide +kernel
#print axioms case3PortBValid183

theorem case3PortBLocal183 : case3BEntry183 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal183

theorem case3PortBValid184 : case3BEntryCheck case3BEntry184 = true := by decide +kernel
#print axioms case3PortBValid184

theorem case3PortBLocal184 : case3BEntry184 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal184

theorem case3PortBValid185 : case3BEntryCheck case3BEntry185 = true := by decide +kernel
#print axioms case3PortBValid185

theorem case3PortBLocal185 : case3BEntry185 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal185

theorem case3PortBValid186 : case3BEntryCheck case3BEntry186 = true := by decide +kernel
#print axioms case3PortBValid186

theorem case3PortBLocal186 : case3BEntry186 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal186

theorem case3PortBValid187 : case3BEntryCheck case3BEntry187 = true := by decide +kernel
#print axioms case3PortBValid187

theorem case3PortBLocal187 : case3BEntry187 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal187

theorem case3PortBValid188 : case3BEntryCheck case3BEntry188 = true := by decide +kernel
#print axioms case3PortBValid188

theorem case3PortBLocal188 : case3BEntry188 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal188

theorem case3PortBValid189 : case3BEntryCheck case3BEntry189 = true := by decide +kernel
#print axioms case3PortBValid189

theorem case3PortBLocal189 : case3BEntry189 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal189

theorem case3PortBValid190 : case3BEntryCheck case3BEntry190 = true := by decide +kernel
#print axioms case3PortBValid190

theorem case3PortBLocal190 : case3BEntry190 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal190

theorem case3PortBValid191 : case3BEntryCheck case3BEntry191 = true := by decide +kernel
#print axioms case3PortBValid191

theorem case3PortBLocal191 : case3BEntry191 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal191

theorem case3PortBValid192 : case3BEntryCheck case3BEntry192 = true := by decide +kernel
#print axioms case3PortBValid192

theorem case3PortBLocal192 : case3BEntry192 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal192

theorem case3PortBValid193 : case3BEntryCheck case3BEntry193 = true := by decide +kernel
#print axioms case3PortBValid193

theorem case3PortBLocal193 : case3BEntry193 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal193

theorem case3PortBValid194 : case3BEntryCheck case3BEntry194 = true := by decide +kernel
#print axioms case3PortBValid194

theorem case3PortBLocal194 : case3BEntry194 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal194

theorem case3PortBValid195 : case3BEntryCheck case3BEntry195 = true := by decide +kernel
#print axioms case3PortBValid195

theorem case3PortBLocal195 : case3BEntry195 ∈ case3BPart6 := by
  have h := List.getElem_mem (l := case3BPart6) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal195

theorem case3BBatchValid6 : (case3BBatch 6).all case3BEntryCheck = true := by
  rw [case3PortBatch6]
  simp only [case3BPart6, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid168, case3PortBValid169, case3PortBValid170, case3PortBValid171, case3PortBValid172, case3PortBValid173, case3PortBValid174, case3PortBValid175, case3PortBValid176, case3PortBValid177, case3PortBValid178, case3PortBValid179, case3PortBValid180, case3PortBValid181, case3PortBValid182, case3PortBValid183, case3PortBValid184, case3PortBValid185, case3PortBValid186, case3PortBValid187, case3PortBValid188, case3PortBValid189, case3PortBValid190, case3PortBValid191, case3PortBValid192, case3PortBValid193, case3PortBValid194, case3PortBValid195]
#print axioms case3BBatchValid6

theorem case3BKeyBatchNodup6 : (case3BKeyBatch 6).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch6]
  decide +kernel
#print axioms case3BKeyBatchNodup6

theorem case3PortBCross6_7 : ∀ a ∈ (case3BPart6.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross6_7

theorem case3PortBCross6_8 : ∀ a ∈ (case3BPart6.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross6_8

theorem case3PortBCross6_9 : ∀ a ∈ (case3BPart6.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross6_9

end Conjectures.Erdos.P931.FourThree
