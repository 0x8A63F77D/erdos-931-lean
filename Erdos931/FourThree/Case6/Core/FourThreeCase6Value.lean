module
public import Erdos931.FourThree.Case6.Source.FourThreeCase6SourceBKeys
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShapeJoin
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Q1Core
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

@[expose] public section
open Conjectures.Erdos.P931.FourThree
namespace Conjectures.Erdos.P931.FourThree

def case6RowEntryTmp (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 19) : ℤ :=
  let p := a.v / 2
  let η : ℤ := 4 * (i : ℤ)^3 - 20 * (i : ℤ)
  let η8 := η / 8
  let y' : ℤ := if mid then -2 * (y : ℤ) else (y : ℤ)
  if r ≤ a.u ∧ p ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f then
    (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^p *
      (Nat.choose (4 - p) (m - p) : ℤ) * η8^a.s * (η * η / 8)^a.t *
      (Nat.choose a.t f : ℤ) * (Nat.choose a.s (c + f - a.t) : ℤ) *
      y'^(a.s + a.t - c - f) * (x : ℤ)^(19 - a.s - 2 * a.t + 2 * f)
  else 0

lemma case6Entry_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case6Group) (a : Col 19) (coeff : ℤ)
    (ha_s : a.s = g.s) (ha_t : a.t = g.t) (ha_vle : a.v ≤ 9) :
    (if r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 4 then
        coeff * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^(a.v / 2) *
          (Nat.choose (4 - a.v / 2) (m - a.v / 2) : ℤ)
      else 0) * case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ g.s g.t =
      coeff * case6RowEntryTmp i r m mid x y c f a := by
  rw [← ha_s, ← ha_t]
  have hq4 : a.v / 2 ≤ 4 := by omega
  by_cases hl : r ≤ a.u ∧ a.v / 2 ≤ m
  · have hleft : r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 4 := ⟨hl.1,hl.2,hq4⟩
    rw [ite_eq_left hleft]
    by_cases hr0 : f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f
    · have hrow : r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧
          c ≤ a.s + a.t - f := ⟨hl.1,hl.2,hr0⟩
      have hsub : c - (a.t - f) = c + f - a.t := by omega
      cases mid with
      | false =>
        dsimp only [case6RowEntryTmp,case6BVal,case6Branch]
        rw [ite_eq_left hr0,ite_eq_left hrow,hsub]
        simp
        ring
      | true =>
        dsimp only [case6RowEntryTmp,case6BVal,case6Branch]
        have hy : -(2 * (y:ℤ)) = -2 * (y:ℤ) := by ring
        rw [ite_eq_left hr0,ite_eq_left hrow,hsub,hy]
        simp
        ring
    · have hrow : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧
          c ≤ a.s + a.t - f) := fun h => hr0 h.2.2
      cases mid <;> dsimp only [case6RowEntryTmp,case6BVal,case6Branch]
      all_goals rw [ite_eq_right hr0,ite_eq_right hrow]
      all_goals simp
  · have hl3 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 4) := fun h => hl ⟨h.1,h.2.1⟩
    have hrow : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧
        c ≤ a.s + a.t - f) := fun h => hl ⟨h.1,h.2.1⟩
    rw [ite_eq_right hl3]
    cases mid <;> dsimp only [case6RowEntryTmp,case6BVal,case6Branch]
    all_goals rw [ite_eq_right hrow]
    all_goals simp

lemma case6LookupB_eq_of_mem {l : List (Case6RowKey × List (ℕ × ℤ))}
    (hn : (l.map Prod.fst).Nodup) {k : Case6RowKey} {v : List (ℕ × ℤ)}
    (h : (k, v) ∈ l) : case6LookupB l k = v := by
  induction l generalizing k v with
  | nil => simp at h
  | cons e es ih =>
    rcases e with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq
      simp [case6LookupB]
    · have hne : k0 ≠ k := by
        intro hk
        apply hn.1
        exact List.mem_map.mpr ⟨(k, v), hmem, by simp [hk]⟩
      simp [case6LookupB, hne]
      exact ih hn.2 hmem

/-- Exact row value from a literal, checked member of the original B table.
This avoids evaluating a deep full-table lookup while preserving the original
RowValue definition. -/
theorem case6RowOK_of_entry (p : ℕ × Case6RowKey)
    (e : Case6RowKey × List (ℕ × ℤ)) (he : e ∈ case6BTable)
    (hk : e.1=p.2)
    (hv : case6BValue e.2 (case6LookupBlock case6BlockCache p.1)=0) :
    case6RowOk p = true := by
  rcases e with ⟨k,v⟩
  change k=p.2 at hk
  have hlookup := case6LookupB_eq_of_mem case6BKeysNodup he
  unfold case6RowOk case6RowValue
  rw [← hk,hlookup]
  exact decide_eq_true hv

theorem case6RowKeyMem_of_entry (p : ℕ × Case6RowKey)
    (e : Case6RowKey × List (ℕ × ℤ)) (he : e ∈ case6BTable)
    (hk : e.1=p.2) : p.2 ∈ case6BTable.map Prod.fst :=
  List.mem_map.mpr ⟨e,he,hk⟩

lemma case6BLookup_eq (k : Case6RowKey) (hk : k ∈ case6BTable.map Prod.fst) :
    case6LookupB case6BTable k = case6BSparse k := by
  obtain ⟨e, he, hk'⟩ := List.mem_map.mp hk
  rcases e with ⟨k', v⟩
  simp only at hk'
  subst k'
  have hval := case6LookupB_eq_of_mem case6BKeysNodup he
  rw [hval]
  have hall := List.all_eq_true.mp case6BTableValid (k, v) he
  exact of_decide_eq_true hall

lemma case6Foldl_filterMap_zero (l : List ℕ) (g h : ℕ → ℤ) (acc : ℤ) :
    (l.filterMap (fun i => if g i = 0 then none else some (i, g i))).foldl
        (fun acc p => acc + h p.1 * p.2) acc =
      l.foldl (fun acc i => acc + h i * g i) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
    by_cases hg : g a = 0
    · simp [List.filterMap, hg, ih]
    · simp only [List.filterMap, hg, ite_false, List.foldl_cons]
      rw [ih (acc + h a * g a)]

lemma case6BValue_sparse_fin (k : Case6RowKey) (cs : List ℤ) :
    case6BValue (case6BSparse k) cs =
      ∑ gi : Fin case6Groups.length,
        cs.getD gi.val 0 * case6BVal k (case6Groups.get gi).s (case6Groups.get gi).t := by
  unfold case6BValue case6BSparse
  rw [case6Foldl_filterMap_zero (List.range case6Groups.length)
    (fun gi => case6BVal k (case6Groups.getD gi ⟨0,0,[]⟩).s (case6Groups.getD gi ⟨0,0,[]⟩).t)
    (fun gi => cs.getD gi 0) 0]
  rw [Fin.sum_univ_def]
  set f : ℕ → ℤ := fun gi =>
    cs.getD gi 0 * case6BVal k (case6Groups.getD gi ⟨0,0,[]⟩).s
      (case6Groups.getD gi ⟨0,0,[]⟩).t
  have hfold : List.foldl (fun acc i => acc + f i) (0 : ℤ)
      (List.range case6Groups.length) =
      ((List.range case6Groups.length).map f).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
  rw [hfold]
  apply congrArg List.sum
  have hfr : List.map Fin.val (List.finRange case6Groups.length) =
      List.range case6Groups.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      simp
  rw [← hfr, List.map_map]
  apply List.map_congr_left
  intro gi hgi
  simp only [List.mem_finRange] at hgi
  change cs.getD gi.val 0 * case6BVal k (case6Groups.getD gi.val ⟨0,0,[]⟩).s
      (case6Groups.getD gi.val ⟨0,0,[]⟩).t =
    cs.getD gi.val 0 * case6BVal k (case6Groups.get gi).s (case6Groups.get gi).t
  rw [List.getD_eq_getElem _ _ gi.isLt]
  simp [List.get_eq_getElem]

theorem case6GroupsShape_at {g : Case6Group} (hg : g ∈ case6Groups) :
    ∀ e ∈ g.entries, e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 9 := by
  have hall := List.all_eq_true.mp case6GroupsShape g hg
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

lemma case6Contraction_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case6Group) (hg : g ∈ case6Groups) :
    case6RawContraction i r m g * case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e =>
        e.2 * case6RowEntryTmp i r m mid x y c f e.1)).sum := by
  have hshape := case6GroupsShape_at hg
  unfold case6RawContraction
  let gfun : Col 19 × ℤ → ℤ := fun e =>
    if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 4 then
      e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
        (Nat.choose (4 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
    else 0
  change List.foldl (fun acc e => acc + gfun e) 0 g.entries *
      case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case6RowEntryTmp i r m mid x y c f e.1)).sum
  have hfold : ∀ (l : List (Col 19 × ℤ)) (z : ℤ),
      List.foldl (fun acc e => acc + gfun e) z l = z + (l.map gfun).sum := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons a as ih =>
      intro z
      rw [List.foldl_cons, ih (z + gfun a)]
      simp only [List.map_cons,List.sum_cons]
      ring
  rw [hfold g.entries 0]
  simp
  change ((g.entries.map (fun e =>
      if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 4 then
        e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
          (Nat.choose (4 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
      else 0)).sum) * case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case6RowEntryTmp i r m mid x y c f e.1)).sum
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hs := (hshape e he).1
  have ht := (hshape e he).2.1
  have hv := (hshape e he).2.2
  exact case6Entry_mul_bVal i r m mid x y c f g e.1 e.2 hs ht hv

lemma case6GroupBlock_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case6Group) (hg : g ∈ case6Groups) (_hr : r < 10) :
    case6GroupBlock i r m g * case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e => e.2 * case6RowEntryTmp i r m mid x y c f e.1)).sum +
      (if g.s = 0 ∧ g.t = 0 then
        case6TopCoeff * case6RowEntryTmp i r m mid x y c f case6Top else 0) := by
  unfold case6GroupBlock
  rw [add_mul, case6Contraction_mul_bVal i r m mid x y c f g hg]
  by_cases hg70 : g.s = 0 ∧ g.t = 0
  · simp only [ite_eq_left hg70]
    have htop := case6Entry_mul_bVal i r m mid x y c f g case6Top case6TopCoeff
      hg70.1.symm hg70.2.symm (by decide)
    exact congrArg (fun z => (g.entries.map
      (fun e => e.2 * case6RowEntryTmp i r m mid x y c f e.1)).sum + z) htop
  · simp [hg70]

theorem case6RowValue_eq_sum_fin (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 10) (hm : m < 5)
    (hkey : (⟨i, case6Branch mid, x, y, c, f⟩ : Case6RowKey) ∈
      case6BTable.map Prod.fst) :
    case6RowValue (case6BlockIndex i r m, ⟨i, case6Branch mid, x, y, c, f⟩) =
      ∑ gi : Fin case6Groups.length,
        case6GroupBlock i r m (case6Groups.get gi) *
          case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ (case6Groups.get gi).s (case6Groups.get gi).t := by
  unfold case6RowValue
  rw [case6BLookup_eq _ hkey, case6BlockLookup_raw i r m hi hr hm]
  rw [case6BValue_sparse_fin]
  apply Finset.sum_congr rfl
  intro gi _
  rw [case6RawBlock_getD]

theorem case6TopIndicatorSum (X : ℤ) :
    (case6Groups.map (fun g => if g.s = 0 ∧ g.t = 0 then X else 0)).sum = X := by
  let p : Case6Group → Prop := fun g => g.s = 0 ∧ g.t = 0
  have hite : (List.map (fun g => if g.s = 0 ∧ g.t = 0 then X else 0) case6Groups) =
      List.map (fun a => if p a then (fun _ => X) a else (fun _ => 0) a) case6Groups := rfl
  rw [hite, List.sum_map_ite p (fun _ => X) (fun _ => 0) case6Groups]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp case6TopFilterLen
  have hmap1 : (case6Groups.filter (fun g => decide (p g))).map (fun _ => X) = [X] := by
    rw [ha]; simp
  rw [hmap1]
  simp

theorem case6FinSumGet (F : Case6Group → ℤ) :
    (∑ gi : Fin case6Groups.length, F (case6Groups.get gi)) =
      (case6Groups.map F).sum := by
  rw [Fin.sum_univ_def]
  change (List.map (F ∘ case6Groups.get) (List.finRange case6Groups.length)).sum =
    (case6Groups.map F).sum
  rw [← List.map_map, List.map_get_finRange]

#print axioms case6RowOK_of_entry
#print axioms case6RowKeyMem_of_entry
#print axioms case6GroupBlock_mul_bVal
#print axioms case6RowValue_eq_sum_fin

end Conjectures.Erdos.P931.FourThree
