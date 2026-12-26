module
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceBKeys
public import Erdos931.FourThree.Case4.Core.FourThreeCase4GroupShapeJoin
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

@[expose] public section

open Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

def case4RowEntryTmp (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 21) : ℤ :=
  let p := a.v / 2
  let η : ℤ := 4 * (i : ℤ)^3 - 20 * (i : ℤ)
  let η8 := η / 8
  let y' : ℤ := if mid then -2 * (y : ℤ) else (y : ℤ)
  if r ≤ a.u ∧ p ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f then
    (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^p *
      (Nat.choose (5 - p) (m - p) : ℤ) * η8^a.s * (η * η / 8)^a.t *
      (Nat.choose a.t f : ℤ) * (Nat.choose a.s (c + f - a.t) : ℤ) *
      y'^(a.s + a.t - c - f) * (x : ℤ)^(21 - a.s - 2 * a.t + 2 * f)
  else 0

lemma case4Entry_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case4Group) (a : Col 21) (coeff : ℤ)
    (ha_s : a.s = g.s) (ha_t : a.t = g.t) (ha_vle : a.v ≤ 11) :
    (if r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 5 then
        coeff * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^(a.v / 2) *
          (Nat.choose (5 - a.v / 2) (m - a.v / 2) : ℤ)
      else 0) * case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ g.s g.t =
      coeff * case4RowEntryTmp i r m mid x y c f a := by
  rw [← ha_s, ← ha_t]
  have hqV : a.v / 2 ≤ 5 := by omega
  by_cases hl : r ≤ a.u ∧ a.v / 2 ≤ m
  · have hleft : r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 5 := ⟨hl.1, hl.2, hqV⟩
    rw [ite_eq_left hleft]
    by_cases hr0 : f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f
    · have hrow : r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧
          c ≤ a.s + a.t - f := ⟨hl.1, hl.2, hr0⟩
      have hsub : c - (a.t - f) = c + f - a.t := by omega
      cases mid with
      | false =>
        dsimp only [case4RowEntryTmp, case4BVal, case4Branch]
        rw [ite_eq_left hr0, ite_eq_left hrow, hsub]
        simp
        ring
      | true =>
        dsimp only [case4RowEntryTmp, case4BVal, case4Branch]
        have hy : -(2 * (y : ℤ)) = -2 * (y : ℤ) := by ring
        rw [ite_eq_left hr0, ite_eq_left hrow, hsub, hy]
        simp
        ring
    · have hrow : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧
          c ≤ a.s + a.t - f) := fun h => hr0 h.2.2
      cases mid <;> dsimp only [case4RowEntryTmp, case4BVal, case4Branch]
      all_goals rw [ite_eq_right hr0, ite_eq_right hrow]
      all_goals simp
  · have hl3 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 5) := fun h => hl ⟨h.1, h.2.1⟩
    have hrow : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧
        c ≤ a.s + a.t - f) := fun h => hl ⟨h.1, h.2.1⟩
    rw [ite_eq_right hl3]
    cases mid <;> dsimp only [case4RowEntryTmp, case4BVal, case4Branch]
    all_goals rw [ite_eq_right hrow]
    all_goals simp

lemma case4LookupB_eq_of_mem {l : List (Case4RowKey × List (ℕ × ℤ))}
    (hn : (l.map Prod.fst).Nodup) {k : Case4RowKey} {v : List (ℕ × ℤ)}
    (h : (k, v) ∈ l) : case4LookupB l k = v := by
  induction l generalizing k v with
  | nil => simp at h
  | cons e es ih =>
    rcases e with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq
      simp [case4LookupB]
    · have hne : k0 ≠ k := by
        intro hk
        apply hn.1
        exact List.mem_map.mpr ⟨(k, v), hmem, by simp [hk]⟩
      simp [case4LookupB, hne]
      exact ih hn.2 hmem

theorem case4RowOK_of_entry (p : ℕ × Case4RowKey)
    (e : Case4RowKey × List (ℕ × ℤ)) (he : e ∈ case4BTable)
    (hk : e.1 = p.2)
    (hv : case4BValue e.2 (case4LookupBlock case4BlockCache p.1) = 0) :
    case4RowOk p = true := by
  rcases e with ⟨k, v⟩
  change k = p.2 at hk
  have hlookup := case4LookupB_eq_of_mem case4BKeysNodup he
  unfold case4RowOk case4RowValue
  rw [← hk, hlookup]
  exact decide_eq_true hv

theorem case4RowKeyMem_of_entry (p : ℕ × Case4RowKey)
    (e : Case4RowKey × List (ℕ × ℤ)) (he : e ∈ case4BTable)
    (hk : e.1 = p.2) : p.2 ∈ case4BTable.map Prod.fst :=
  List.mem_map.mpr ⟨e, he, hk⟩

lemma case4BLookup_eq (k : Case4RowKey) (hk : k ∈ case4BTable.map Prod.fst) :
    case4LookupB case4BTable k = case4BSparse k := by
  obtain ⟨e, he, hk'⟩ := List.mem_map.mp hk
  rcases e with ⟨k', v⟩
  simp only at hk'
  subst k'
  have hval := case4LookupB_eq_of_mem case4BKeysNodup he
  rw [hval]
  have hall := List.all_eq_true.mp case4BTableValid (k, v) he
  exact of_decide_eq_true hall

lemma case4Foldl_filterMap_zero (l : List ℕ) (g h : ℕ → ℤ) (acc : ℤ) :
    (l.filterMap (fun i => if g i = 0 then none else some (i, g i))).foldl
        (fun acc p => acc + h p.1 * p.2) acc =
      l.foldl (fun acc i => acc + h i * g i) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
    by_cases hg : g a = 0
    · simp [List.filterMap, hg, List.foldl, ih]
    · simp only [List.filterMap, hg, ite_false, List.foldl_cons]
      rw [ih (acc + h a * g a)]

lemma case4BValue_sparse_fin (k : Case4RowKey) (cs : List ℤ) :
    case4BValue (case4BSparse k) cs =
      ∑ gi : Fin case4Groups.length,
        cs.getD gi.val 0 * case4BVal k (case4Groups.get gi).s (case4Groups.get gi).t := by
  unfold case4BValue case4BSparse
  rw [case4Foldl_filterMap_zero (List.range case4Groups.length)
    (fun gi => case4BVal k (case4Groups.getD gi ⟨0,0,[]⟩).s (case4Groups.getD gi ⟨0,0,[]⟩).t)
    (fun gi => cs.getD gi 0) 0]
  rw [Fin.sum_univ_def]
  set f : ℕ → ℤ := fun gi =>
    cs.getD gi 0 * case4BVal k (case4Groups.getD gi ⟨0,0,[]⟩).s
      (case4Groups.getD gi ⟨0,0,[]⟩).t
  have hfold : List.foldl (fun acc i => acc + f i) (0 : ℤ)
      (List.range case4Groups.length) =
      ((List.range case4Groups.length).map f).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
  rw [hfold]
  apply congrArg List.sum
  have hfr : List.map Fin.val (List.finRange case4Groups.length) =
      List.range case4Groups.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      simp
  rw [← hfr, List.map_map]
  apply List.map_congr_left
  intro gi hgi
  simp only [List.mem_finRange] at hgi
  change cs.getD gi.val 0 * case4BVal k (case4Groups.getD gi.val ⟨0,0,[]⟩).s
      (case4Groups.getD gi.val ⟨0,0,[]⟩).t =
    cs.getD gi.val 0 * case4BVal k (case4Groups.get gi).s (case4Groups.get gi).t
  rw [List.getD_eq_getElem _ _ gi.isLt]
  simp [List.get_eq_getElem]

theorem case4GroupsShape_at {g : Case4Group} (hg : g ∈ case4Groups) :
    ∀ e ∈ g.entries, e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11 := by
  have hall := List.all_eq_true.mp case4GroupsShape g hg
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

lemma case4Contraction_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case4Group) (hg : g ∈ case4Groups) :
    case4RawContraction i r m g * case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e =>
        e.2 * case4RowEntryTmp i r m mid x y c f e.1)).sum := by
  have hshape := case4GroupsShape_at hg
  unfold case4RawContraction
  let gfun : Col 21 × ℤ → ℤ := fun e =>
    if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 5 then
      e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
        (Nat.choose (5 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
    else 0
  change List.foldl (fun acc e => acc + gfun e) 0 g.entries *
      case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case4RowEntryTmp i r m mid x y c f e.1)).sum
  have hfold : ∀ (l : List (Col 21 × ℤ)) (z : ℤ),
      List.foldl (fun acc e => acc + gfun e) z l = z + (l.map gfun).sum := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons a as ih =>
      intro z
      rw [List.foldl_cons, ih (z + gfun a)]
      simp only [List.map_cons, List.sum_cons]
      ring
  rw [hfold g.entries 0]
  simp
  change ((g.entries.map (fun e =>
      if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 5 then
        e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
          (Nat.choose (5 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
      else 0)).sum) * case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case4RowEntryTmp i r m mid x y c f e.1)).sum
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact case4Entry_mul_bVal i r m mid x y c f g e.1 e.2 (hshape e he).1 (hshape e he).2.1 (hshape e he).2.2

lemma case4GroupBlock_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case4Group) (hg : g ∈ case4Groups) (hr : r < 12) :
    case4GroupBlock i r m g * case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e => e.2 * case4RowEntryTmp i r m mid x y c f e.1)).sum +
      (if g.s = 7 ∧ g.t = 0 then
        case4TopCoeff * case4RowEntryTmp i r m mid x y c f case4Top else 0) := by
  unfold case4GroupBlock
  rw [add_mul, case4Contraction_mul_bVal i r m mid x y c f g hg]
  by_cases hgtop : g.s = 7 ∧ g.t = 0
  · simp only [ite_eq_left hgtop]
    have htop := case4Entry_mul_bVal i r m mid x y c f g case4Top case4TopCoeff
      (by simp [case4Top, hgtop.1]) (by simp [case4Top, hgtop.2]) (by decide)
    have hrtop : r ≤ 23 := by omega
    simpa [case4Top, hrtop, hgtop.1, hgtop.2] using htop
  · simp [hgtop]

theorem case4RowValue_eq_sum_fin (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 12) (hm : m < 6)
    (hkey : (⟨i, case4Branch mid, x, y, c, f⟩ : Case4RowKey) ∈
      case4BTable.map Prod.fst) :
    case4RowValue (case4BlockIndex i r m, ⟨i, case4Branch mid, x, y, c, f⟩) =
      ∑ gi : Fin case4Groups.length,
        case4GroupBlock i r m (case4Groups.get gi) *
          case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ (case4Groups.get gi).s (case4Groups.get gi).t := by
  unfold case4RowValue
  rw [case4BLookup_eq _ hkey, case4BlockLookup_raw i r m hi hr hm]
  rw [case4BValue_sparse_fin]
  apply Finset.sum_congr rfl
  intro gi _
  rw [case4RawBlock_getD]

theorem case4TopIndicatorSum (X : ℤ) :
    (case4Groups.map (fun g => if g.s = 7 ∧ g.t = 0 then X else 0)).sum = X := by
  let p : Case4Group → Prop := fun g => g.s = 7 ∧ g.t = 0
  have hite : (List.map (fun g => if g.s = 7 ∧ g.t = 0 then X else 0) case4Groups) =
      List.map (fun a => if p a then (fun _ => X) a else (fun _ => 0) a) case4Groups := rfl
  rw [hite, List.sum_map_ite p (fun _ => X) (fun _ => 0) case4Groups]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp case4TopFilterLen
  have hmap1 : (case4Groups.filter (fun g => decide (p g))).map (fun _ => X) = [X] := by
    rw [ha]; simp
  rw [hmap1]
  simp

#print axioms case4RowOK_of_entry
#print axioms case4RowKeyMem_of_entry
#print axioms case4GroupBlock_mul_bVal
#print axioms case4RowValue_eq_sum_fin

end Conjectures.Erdos.P931.FourThree
