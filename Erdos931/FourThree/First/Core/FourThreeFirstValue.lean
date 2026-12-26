module
public import Erdos931.FourThree.First.Source.FourThreeFirstSource
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

@[expose] public section
open Conjectures.Erdos.P931.FourThree
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace Conjectures.Erdos.P931.FourThree

def rowEntryTmp (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 15) : ℤ :=
  let p := a.v / 2
  let η : ℤ := 4 * (i : ℤ)^3 - 20 * (i : ℤ)
  let η8 := η / 8
  let y' : ℤ := if mid then -2 * (y : ℤ) else (y : ℤ)
  if r ≤ a.u ∧ p ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f then
    (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^p *
      (Nat.choose (6 - p) (m - p) : ℤ) * η8^a.s * (η * η / 8)^a.t *
      (Nat.choose a.t f : ℤ) * (Nat.choose a.s (c + f - a.t) : ℤ) *
      y'^(a.s + a.t - c - f) * (x : ℤ)^(15 - a.s - 2 * a.t + 2 * f)
  else 0

lemma entry_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : FirstGroup) (a : Col 15) (coeff : ℤ)
    (ha_s : a.s = g.s) (ha_t : a.t = g.t) (ha_vle : a.v ≤ 13) :
    (if r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 6 then
        coeff * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^(a.v / 2) *
          (Nat.choose (6 - a.v / 2) (m - a.v / 2) : ℤ)
      else 0) * firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ g.s g.t =
      coeff * rowEntryTmp i r m mid x y c f a := by
  rw [← ha_s, ← ha_t]
  have hq6 : a.v / 2 ≤ 6 := by omega
  have hrt : (f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f) ↔
      (f ≤ a.t ∧ a.t ≤ c + f ∧ c ≤ a.s + a.t - f) := by omega
  by_cases hl : r ≤ a.u ∧ a.v / 2 ≤ m
  · by_cases hr : f ≤ a.t ∧ a.t ≤ c + f ∧ c ≤ a.s + a.t - f
    · have hr0 : f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f := hrt.mpr hr
      have hsub : c - (a.t - f) = c + f - a.t := by omega
      cases mid <;>
        simp [rowEntryTmp, firstBVal, firstBranch, hl.1, hl.2, hr.1, hr.2.1, hr.2.2,
          hr0.1, hr0.2.1, hr0.2.2, hq6, hsub] <;>
        ring
    · have hr0 : ¬(f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f) := by omega
      cases mid <;>
        simp [rowEntryTmp, firstBVal, firstBranch, hl.1, hl.2, hr, hr0, hq6]
  · have hl3 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 6) := by omega
    have hl0 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t ≤ c + f ∧
        c ≤ a.s + a.t - f) := by omega
    cases mid <;>
      simp [rowEntryTmp, firstBVal, firstBranch, hl, hl3, hl0]

lemma lookupB_eq_of_mem {l : List (FirstRowKey × List (ℕ × ℤ))}
    (hn : (l.map Prod.fst).Nodup) {k : FirstRowKey} {v : List (ℕ × ℤ)}
    (h : (k, v) ∈ l) : firstLookupB l k = v := by
  induction l generalizing k v with
  | nil => simp at h
  | cons e es ih =>
    rcases e with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq
      simp [firstLookupB]
    · have hne : k0 ≠ k := by
        intro hk
        apply hn.1
        exact List.mem_map.mpr ⟨(k, v), hmem, by simp [hk]⟩
      simp [firstLookupB, hne]
      exact ih hn.2 hmem

lemma firstBLookup_eq (k : FirstRowKey) (hk : k ∈ firstBTable.map Prod.fst) :
    firstLookupB firstBTable k = firstBSparse k := by
  obtain ⟨e, he, hk'⟩ := List.mem_map.mp hk
  rcases e with ⟨k', v⟩
  simp only at hk'
  subst k'
  have hval := lookupB_eq_of_mem firstBKeysNodup he
  rw [hval]
  have hall := List.all_eq_true.mp firstBTableValid (k, v) he
  exact of_decide_eq_true hall

lemma foldl_filterMap_zero (l : List ℕ) (g h : ℕ → ℤ) (acc : ℤ) :
    (l.filterMap (fun i => if g i = 0 then none else some (i, g i))).foldl
        (fun acc p => acc + h p.1 * p.2) acc =
      l.foldl (fun acc i => acc + h i * g i) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
    by_cases hg : g a = 0
    · simp [List.filterMap, hg, List.foldl, ih, hg]
    · simp only [List.filterMap, hg, ite_false, List.foldl_cons]
      rw [ih (acc + h a * g a)]

lemma bValue_sparse_fin (k : FirstRowKey) (cs : List ℤ) :
    firstBValue (firstBSparse k) cs =
      ∑ gi : Fin firstGroups.length,
        cs.getD gi.val 0 * firstBVal k (firstGroups.get gi).s (firstGroups.get gi).t := by
  unfold firstBValue firstBSparse
  rw [foldl_filterMap_zero (List.range firstGroups.length)
    (fun gi => firstBVal k (firstGroups.getD gi ⟨0,0,[]⟩).s (firstGroups.getD gi ⟨0,0,[]⟩).t)
    (fun gi => cs.getD gi 0) 0]
  rw [Fin.sum_univ_def]
  set f : ℕ → ℤ := fun gi =>
    cs.getD gi 0 * firstBVal k (firstGroups.getD gi ⟨0,0,[]⟩).s
      (firstGroups.getD gi ⟨0,0,[]⟩).t
  have hfold : List.foldl (fun acc i => acc + f i) (0 : ℤ)
      (List.range firstGroups.length) =
      ((List.range firstGroups.length).map f).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
  rw [hfold]
  apply congrArg List.sum
  have hfr : List.map Fin.val (List.finRange firstGroups.length) =
      List.range firstGroups.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      simp
  rw [← hfr, List.map_map]
  apply List.map_congr_left
  intro gi hgi
  simp only [List.mem_finRange] at hgi
  change cs.getD gi.val 0 * firstBVal k (firstGroups.getD gi.val ⟨0,0,[]⟩).s
      (firstGroups.getD gi.val ⟨0,0,[]⟩).t =
    cs.getD gi.val 0 * firstBVal k (firstGroups.get gi).s (firstGroups.get gi).t
  rw [List.getD_eq_getElem _ _ gi.isLt]
  simp [List.get_eq_getElem]

theorem firstPortShape0 : firstGroup0.entries.all (fun e => decide (e.1.s = firstGroup0.s ∧ e.1.t = firstGroup0.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape0

theorem firstPortShape1 : firstGroup1.entries.all (fun e => decide (e.1.s = firstGroup1.s ∧ e.1.t = firstGroup1.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape1

theorem firstPortShape2 : firstGroup2.entries.all (fun e => decide (e.1.s = firstGroup2.s ∧ e.1.t = firstGroup2.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape2

theorem firstPortShape3 : firstGroup3.entries.all (fun e => decide (e.1.s = firstGroup3.s ∧ e.1.t = firstGroup3.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape3

theorem firstPortShape4 : firstGroup4.entries.all (fun e => decide (e.1.s = firstGroup4.s ∧ e.1.t = firstGroup4.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape4

theorem firstPortShape5 : firstGroup5.entries.all (fun e => decide (e.1.s = firstGroup5.s ∧ e.1.t = firstGroup5.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape5

theorem firstPortShape6 : firstGroup6.entries.all (fun e => decide (e.1.s = firstGroup6.s ∧ e.1.t = firstGroup6.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape6

theorem firstPortShape7 : firstGroup7.entries.all (fun e => decide (e.1.s = firstGroup7.s ∧ e.1.t = firstGroup7.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape7

theorem firstPortShape8 : firstGroup8.entries.all (fun e => decide (e.1.s = firstGroup8.s ∧ e.1.t = firstGroup8.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape8

theorem firstPortShape9 : firstGroup9.entries.all (fun e => decide (e.1.s = firstGroup9.s ∧ e.1.t = firstGroup9.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape9

theorem firstPortShape10 : firstGroup10.entries.all (fun e => decide (e.1.s = firstGroup10.s ∧ e.1.t = firstGroup10.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape10

theorem firstPortShape11 : firstGroup11.entries.all (fun e => decide (e.1.s = firstGroup11.s ∧ e.1.t = firstGroup11.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape11

theorem firstPortShape12 : firstGroup12.entries.all (fun e => decide (e.1.s = firstGroup12.s ∧ e.1.t = firstGroup12.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape12

theorem firstPortShape13 : firstGroup13.entries.all (fun e => decide (e.1.s = firstGroup13.s ∧ e.1.t = firstGroup13.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape13

theorem firstPortShape14 : firstGroup14.entries.all (fun e => decide (e.1.s = firstGroup14.s ∧ e.1.t = firstGroup14.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape14

theorem firstPortShape15 : firstGroup15.entries.all (fun e => decide (e.1.s = firstGroup15.s ∧ e.1.t = firstGroup15.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape15

theorem firstPortShape16 : firstGroup16.entries.all (fun e => decide (e.1.s = firstGroup16.s ∧ e.1.t = firstGroup16.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape16

theorem firstPortShape17 : firstGroup17.entries.all (fun e => decide (e.1.s = firstGroup17.s ∧ e.1.t = firstGroup17.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape17

theorem firstPortShape18 : firstGroup18.entries.all (fun e => decide (e.1.s = firstGroup18.s ∧ e.1.t = firstGroup18.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape18

theorem firstPortShape19 : firstGroup19.entries.all (fun e => decide (e.1.s = firstGroup19.s ∧ e.1.t = firstGroup19.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape19

theorem firstPortShape20 : firstGroup20.entries.all (fun e => decide (e.1.s = firstGroup20.s ∧ e.1.t = firstGroup20.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape20

theorem firstPortShape21 : firstGroup21.entries.all (fun e => decide (e.1.s = firstGroup21.s ∧ e.1.t = firstGroup21.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape21

theorem firstPortShape22 : firstGroup22.entries.all (fun e => decide (e.1.s = firstGroup22.s ∧ e.1.t = firstGroup22.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape22

theorem firstPortShape23 : firstGroup23.entries.all (fun e => decide (e.1.s = firstGroup23.s ∧ e.1.t = firstGroup23.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape23

theorem firstPortShape24 : firstGroup24.entries.all (fun e => decide (e.1.s = firstGroup24.s ∧ e.1.t = firstGroup24.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape24

theorem firstPortShape25 : firstGroup25.entries.all (fun e => decide (e.1.s = firstGroup25.s ∧ e.1.t = firstGroup25.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape25

theorem firstPortShape26 : firstGroup26.entries.all (fun e => decide (e.1.s = firstGroup26.s ∧ e.1.t = firstGroup26.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape26

theorem firstPortShape27 : firstGroup27.entries.all (fun e => decide (e.1.s = firstGroup27.s ∧ e.1.t = firstGroup27.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape27

theorem firstPortShape28 : firstGroup28.entries.all (fun e => decide (e.1.s = firstGroup28.s ∧ e.1.t = firstGroup28.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape28

theorem firstPortShape29 : firstGroup29.entries.all (fun e => decide (e.1.s = firstGroup29.s ∧ e.1.t = firstGroup29.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape29

theorem firstPortShape30 : firstGroup30.entries.all (fun e => decide (e.1.s = firstGroup30.s ∧ e.1.t = firstGroup30.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape30

theorem firstPortShape31 : firstGroup31.entries.all (fun e => decide (e.1.s = firstGroup31.s ∧ e.1.t = firstGroup31.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape31

theorem firstPortShape32 : firstGroup32.entries.all (fun e => decide (e.1.s = firstGroup32.s ∧ e.1.t = firstGroup32.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape32

theorem firstPortShape33 : firstGroup33.entries.all (fun e => decide (e.1.s = firstGroup33.s ∧ e.1.t = firstGroup33.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape33

theorem firstPortShape34 : firstGroup34.entries.all (fun e => decide (e.1.s = firstGroup34.s ∧ e.1.t = firstGroup34.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape34

theorem firstPortShape35 : firstGroup35.entries.all (fun e => decide (e.1.s = firstGroup35.s ∧ e.1.t = firstGroup35.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape35

theorem firstPortShape36 : firstGroup36.entries.all (fun e => decide (e.1.s = firstGroup36.s ∧ e.1.t = firstGroup36.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape36

theorem firstPortShape37 : firstGroup37.entries.all (fun e => decide (e.1.s = firstGroup37.s ∧ e.1.t = firstGroup37.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape37

theorem firstPortShape38 : firstGroup38.entries.all (fun e => decide (e.1.s = firstGroup38.s ∧ e.1.t = firstGroup38.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape38

theorem firstPortShape39 : firstGroup39.entries.all (fun e => decide (e.1.s = firstGroup39.s ∧ e.1.t = firstGroup39.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape39

theorem firstPortShape40 : firstGroup40.entries.all (fun e => decide (e.1.s = firstGroup40.s ∧ e.1.t = firstGroup40.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape40

theorem firstPortShape41 : firstGroup41.entries.all (fun e => decide (e.1.s = firstGroup41.s ∧ e.1.t = firstGroup41.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape41

theorem firstPortShape42 : firstGroup42.entries.all (fun e => decide (e.1.s = firstGroup42.s ∧ e.1.t = firstGroup42.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape42

theorem firstPortShape43 : firstGroup43.entries.all (fun e => decide (e.1.s = firstGroup43.s ∧ e.1.t = firstGroup43.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape43

theorem firstPortShape44 : firstGroup44.entries.all (fun e => decide (e.1.s = firstGroup44.s ∧ e.1.t = firstGroup44.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape44

theorem firstPortShape45 : firstGroup45.entries.all (fun e => decide (e.1.s = firstGroup45.s ∧ e.1.t = firstGroup45.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape45

theorem firstPortShape46 : firstGroup46.entries.all (fun e => decide (e.1.s = firstGroup46.s ∧ e.1.t = firstGroup46.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape46

theorem firstPortShape47 : firstGroup47.entries.all (fun e => decide (e.1.s = firstGroup47.s ∧ e.1.t = firstGroup47.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape47

theorem firstPortShape48 : firstGroup48.entries.all (fun e => decide (e.1.s = firstGroup48.s ∧ e.1.t = firstGroup48.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape48

theorem firstPortShape49 : firstGroup49.entries.all (fun e => decide (e.1.s = firstGroup49.s ∧ e.1.t = firstGroup49.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape49

theorem firstPortShape50 : firstGroup50.entries.all (fun e => decide (e.1.s = firstGroup50.s ∧ e.1.t = firstGroup50.t ∧ e.1.v ≤ 13)) = true := by decide +kernel
#print axioms firstPortShape50

theorem firstGroupsShape :
    firstGroups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13))) = true := by
  simp only [firstGroups, List.all_cons, List.all_nil, Bool.true_and, firstPortShape0, firstPortShape1, firstPortShape2, firstPortShape3, firstPortShape4, firstPortShape5, firstPortShape6, firstPortShape7, firstPortShape8, firstPortShape9, firstPortShape10, firstPortShape11, firstPortShape12, firstPortShape13, firstPortShape14, firstPortShape15, firstPortShape16, firstPortShape17, firstPortShape18, firstPortShape19, firstPortShape20, firstPortShape21, firstPortShape22, firstPortShape23, firstPortShape24, firstPortShape25, firstPortShape26, firstPortShape27, firstPortShape28, firstPortShape29, firstPortShape30, firstPortShape31, firstPortShape32, firstPortShape33, firstPortShape34, firstPortShape35, firstPortShape36, firstPortShape37, firstPortShape38, firstPortShape39, firstPortShape40, firstPortShape41, firstPortShape42, firstPortShape43, firstPortShape44, firstPortShape45, firstPortShape46, firstPortShape47, firstPortShape48, firstPortShape49, firstPortShape50]

theorem firstGroupsLength : firstGroups.length = 51 := by decide

theorem firstRawBlockLength (i r m : ℕ) : (firstRawBlock i r m).length = 51 := by
  simp [firstRawBlock, firstGroupsLength]

def firstGroupBlock (i r m : ℕ) (g : FirstGroup) : ℤ :=
  firstRawContraction i r m g +
    if g.s = 7 ∧ g.t = 0 then
      firstTopCoeff * (Nat.choose 17 r : ℤ) * (i : ℤ)^(17 - r) * (Nat.choose 6 m : ℤ)
    else 0

theorem firstGroupsShape_at {g : FirstGroup} (hg : g ∈ firstGroups) :
    ∀ e ∈ g.entries, e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13 := by
  have hall := List.all_eq_true.mp firstGroupsShape g hg
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

lemma contraction_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : FirstGroup) (hg : g ∈ firstGroups) :
    firstRawContraction i r m g * firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e =>
        e.2 * rowEntryTmp i r m mid x y c f e.1)).sum := by
  have hshape := firstGroupsShape_at hg
  unfold firstRawContraction
  let gfun : Col 15 × ℤ → ℤ := fun e =>
    if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 6 then
      e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
        (Nat.choose (6 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
    else 0
  change List.foldl (fun acc e => acc + gfun e) 0 g.entries *
      firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * rowEntryTmp i r m mid x y c f e.1)).sum
  have hfold : ∀ (l : List (Col 15 × ℤ)) (z : ℤ),
      List.foldl (fun acc e => acc + gfun e) z l = z + (l.map gfun).sum := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons a as ih =>
      intro z
      rw [List.foldl_cons, ih (z + gfun a)]
      simp [List.map, List.sum_cons]
      ring
  rw [hfold g.entries 0]
  simp
  change ((g.entries.map (fun e =>
      if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 6 then
        e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
          (Nat.choose (6 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
      else 0)).sum) * firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * rowEntryTmp i r m mid x y c f e.1)).sum
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hs := (hshape e he).1
  have ht := (hshape e he).2.1
  have hv := (hshape e he).2.2
  exact entry_mul_bVal i r m mid x y c f g e.1 e.2 hs ht hv

lemma groupBlock_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : FirstGroup) (hg : g ∈ firstGroups) (hr : r < 9) :
    firstGroupBlock i r m g * firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e => e.2 * rowEntryTmp i r m mid x y c f e.1)).sum +
      (if g.s = 7 ∧ g.t = 0 then
        firstTopCoeff * rowEntryTmp i r m mid x y c f firstTop else 0) := by
  unfold firstGroupBlock
  rw [add_mul, contraction_mul_bVal i r m mid x y c f g hg]
  by_cases hg70 : g.s = 7 ∧ g.t = 0
  · simp only [hg70, ite_true]
    have htop := entry_mul_bVal i r m mid x y c f g firstTop firstTopCoeff
      (by simp [firstTop, hg70.1]) (by simp [firstTop, hg70.2]) (by simp [firstTop])
    have hr17 : r ≤ 17 := by omega
    simpa [firstTop, hr17, hg70.1, hg70.2] using htop
  · simp [hg70]

theorem firstRawBlock_getD (i r m : ℕ) (gi : Fin firstGroups.length) :
    (firstRawBlock i r m).getD gi.val 0 = firstGroupBlock i r m (firstGroups.get gi) := by
  have hlen : (firstRawBlock i r m).length = firstGroups.length := by
    simp [firstRawBlock]
  have hlt : gi.val < (firstRawBlock i r m).length := by simpa [hlen] using gi.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp [firstRawBlock, firstGroupBlock, List.get_eq_getElem]

theorem firstRowValue_eq_sum_fin (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7)
    (hkey : (⟨i, firstBranch mid, x, y, c, f⟩ : FirstRowKey) ∈
      firstBTable.map Prod.fst) :
    firstRowValue (firstBlockIndex i r m, ⟨i, firstBranch mid, x, y, c, f⟩) =
      ∑ gi : Fin firstGroups.length,
        firstGroupBlock i r m (firstGroups.get gi) *
          firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ (firstGroups.get gi).s (firstGroups.get gi).t := by
  unfold firstRowValue
  rw [firstBLookup_eq _ hkey, firstBlockLookup_raw i r m hi hr hm]
  rw [bValue_sparse_fin]
  apply Finset.sum_congr rfl
  intro gi _
  rw [firstRawBlock_getD]

theorem firstTopFilterLen :
    (firstGroups.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length = 1 := by
  decide

theorem firstTopIndicatorSum (X : ℤ) :
    (firstGroups.map (fun g => if g.s = 7 ∧ g.t = 0 then X else 0)).sum = X := by
  let p : FirstGroup → Prop := fun g => g.s = 7 ∧ g.t = 0
  have hite : (List.map (fun g => if g.s = 7 ∧ g.t = 0 then X else 0) firstGroups) =
      List.map (fun a => if p a then (fun _ => X) a else (fun _ => 0) a) firstGroups := rfl
  rw [hite, List.sum_map_ite p (fun _ => X) (fun _ => 0) firstGroups]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp firstTopFilterLen
  have hmem : a ∈ firstGroups.filter (fun g => decide (p g)) := by
    rw [ha]; simp
  have hpa : p a := of_decide_eq_true (List.mem_filter.mp hmem).2
  have hmap1 : (firstGroups.filter (fun g => decide (p g))).map (fun _ => X) = [X] := by
    rw [ha]; simp
  rw [hmap1]
  simp

theorem firstFinSumGet (F : FirstGroup → ℤ) :
    (∑ gi : Fin firstGroups.length, F (firstGroups.get gi)) =
      (firstGroups.map F).sum := by
  rw [Fin.sum_univ_def]
  change (List.map (F ∘ firstGroups.get) (List.finRange firstGroups.length)).sum =
    (firstGroups.map F).sum
  rw [← List.map_map, List.map_get_finRange]
