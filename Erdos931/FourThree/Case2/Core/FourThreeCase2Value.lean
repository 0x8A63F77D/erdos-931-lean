module
public import Erdos931.FourThree.Case2.Source.FourThreeCase2Source
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

@[expose] public section
open Conjectures.Erdos.P931.FourThree
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace Conjectures.Erdos.P931.FourThree

def case2RowEntryTmp (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 16) : ℤ :=
  let p := a.v / 2
  let η : ℤ := 4 * (i : ℤ)^3 - 20 * (i : ℤ)
  let η8 := η / 8
  let y' : ℤ := if mid then -2 * (y : ℤ) else (y : ℤ)
  if r ≤ a.u ∧ p ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f then
    (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^p *
      (Nat.choose (6 - p) (m - p) : ℤ) * η8^a.s * (η * η / 8)^a.t *
      (Nat.choose a.t f : ℤ) * (Nat.choose a.s (c + f - a.t) : ℤ) *
      y'^(a.s + a.t - c - f) * (x : ℤ)^(16 - a.s - 2 * a.t + 2 * f)
  else 0

lemma case2Entry_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case2Group) (a : Col 16) (coeff : ℤ)
    (ha_s : a.s = g.s) (ha_t : a.t = g.t) (ha_vle : a.v ≤ 13) :
    (if r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 6 then
        coeff * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^(a.v / 2) *
          (Nat.choose (6 - a.v / 2) (m - a.v / 2) : ℤ)
      else 0) * case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ g.s g.t =
      coeff * case2RowEntryTmp i r m mid x y c f a := by
  rw [← ha_s, ← ha_t]
  have hq6 : a.v / 2 ≤ 6 := by omega
  have hrt : (f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f) ↔
      (f ≤ a.t ∧ a.t ≤ c + f ∧ c ≤ a.s + a.t - f) := by omega
  by_cases hl : r ≤ a.u ∧ a.v / 2 ≤ m
  · by_cases hr : f ≤ a.t ∧ a.t ≤ c + f ∧ c ≤ a.s + a.t - f
    · have hr0 : f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f := hrt.mpr hr
      have hsub : c - (a.t - f) = c + f - a.t := by omega
      cases mid <;>
        simp [case2RowEntryTmp, case2BVal, case2Branch, hl.1, hl.2, hr.1, hr.2.1, hr.2.2,
          hr0.1, hr0.2.1, hr0.2.2, hq6, hsub] <;>
        ring
    · have hr0 : ¬(f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f) := by omega
      cases mid <;>
        simp [case2RowEntryTmp, case2BVal, case2Branch, hl.1, hl.2, hr, hr0, hq6]
  · have hl3 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 6) := by omega
    have hl0 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t ≤ c + f ∧
        c ≤ a.s + a.t - f) := by omega
    cases mid <;>
      simp [case2RowEntryTmp, case2BVal, case2Branch, hl, hl3, hl0]

lemma case2LookupB_eq_of_mem {l : List (Case2RowKey × List (ℕ × ℤ))}
    (hn : (l.map Prod.fst).Nodup) {k : Case2RowKey} {v : List (ℕ × ℤ)}
    (h : (k, v) ∈ l) : case2LookupB l k = v := by
  induction l generalizing k v with
  | nil => simp at h
  | cons e es ih =>
    rcases e with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq
      simp [case2LookupB]
    · have hne : k0 ≠ k := by
        intro hk
        apply hn.1
        exact List.mem_map.mpr ⟨(k, v), hmem, by simp [hk]⟩
      simp [case2LookupB, hne]
      exact ih hn.2 hmem

lemma case2BLookup_eq (k : Case2RowKey) (hk : k ∈ case2BTable.map Prod.fst) :
    case2LookupB case2BTable k = case2BSparse k := by
  obtain ⟨e, he, hk'⟩ := List.mem_map.mp hk
  rcases e with ⟨k', v⟩
  simp only at hk'
  subst k'
  have hval := case2LookupB_eq_of_mem case2BKeysNodup he
  rw [hval]
  have hall := List.all_eq_true.mp case2BTableValid (k, v) he
  exact of_decide_eq_true hall

lemma case2Foldl_filterMap_zero (l : List ℕ) (g h : ℕ → ℤ) (acc : ℤ) :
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

lemma case2BValue_sparse_fin (k : Case2RowKey) (cs : List ℤ) :
    case2BValue (case2BSparse k) cs =
      ∑ gi : Fin case2Groups.length,
        cs.getD gi.val 0 * case2BVal k (case2Groups.get gi).s (case2Groups.get gi).t := by
  unfold case2BValue case2BSparse
  rw [case2Foldl_filterMap_zero (List.range case2Groups.length)
    (fun gi => case2BVal k (case2Groups.getD gi ⟨0,0,[]⟩).s (case2Groups.getD gi ⟨0,0,[]⟩).t)
    (fun gi => cs.getD gi 0) 0]
  rw [Fin.sum_univ_def]
  set f : ℕ → ℤ := fun gi =>
    cs.getD gi 0 * case2BVal k (case2Groups.getD gi ⟨0,0,[]⟩).s
      (case2Groups.getD gi ⟨0,0,[]⟩).t
  have hfold : List.foldl (fun acc i => acc + f i) (0 : ℤ)
      (List.range case2Groups.length) =
      ((List.range case2Groups.length).map f).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
  rw [hfold]
  apply congrArg List.sum
  have hfr : List.map Fin.val (List.finRange case2Groups.length) =
      List.range case2Groups.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      simp
  rw [← hfr, List.map_map]
  apply List.map_congr_left
  intro gi hgi
  simp only [List.mem_finRange] at hgi
  change cs.getD gi.val 0 * case2BVal k (case2Groups.getD gi.val ⟨0,0,[]⟩).s
      (case2Groups.getD gi.val ⟨0,0,[]⟩).t =
    cs.getD gi.val 0 * case2BVal k (case2Groups.get gi).s (case2Groups.get gi).t
  rw [List.getD_eq_getElem _ _ gi.isLt]
  simp [List.get_eq_getElem]

theorem case2PortGroup0Shape : case2PortGroup0.entries.all (fun e => decide (e.1.s = case2PortGroup0.s ∧ e.1.t = case2PortGroup0.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup1Shape : case2PortGroup1.entries.all (fun e => decide (e.1.s = case2PortGroup1.s ∧ e.1.t = case2PortGroup1.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup2Shape : case2PortGroup2.entries.all (fun e => decide (e.1.s = case2PortGroup2.s ∧ e.1.t = case2PortGroup2.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup3Shape : case2PortGroup3.entries.all (fun e => decide (e.1.s = case2PortGroup3.s ∧ e.1.t = case2PortGroup3.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup4Shape : case2PortGroup4.entries.all (fun e => decide (e.1.s = case2PortGroup4.s ∧ e.1.t = case2PortGroup4.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup5Shape : case2PortGroup5.entries.all (fun e => decide (e.1.s = case2PortGroup5.s ∧ e.1.t = case2PortGroup5.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup6Shape : case2PortGroup6.entries.all (fun e => decide (e.1.s = case2PortGroup6.s ∧ e.1.t = case2PortGroup6.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup7Shape : case2PortGroup7.entries.all (fun e => decide (e.1.s = case2PortGroup7.s ∧ e.1.t = case2PortGroup7.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup8Shape : case2PortGroup8.entries.all (fun e => decide (e.1.s = case2PortGroup8.s ∧ e.1.t = case2PortGroup8.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup9Shape : case2PortGroup9.entries.all (fun e => decide (e.1.s = case2PortGroup9.s ∧ e.1.t = case2PortGroup9.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup10Shape : case2PortGroup10.entries.all (fun e => decide (e.1.s = case2PortGroup10.s ∧ e.1.t = case2PortGroup10.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup11Shape : case2PortGroup11.entries.all (fun e => decide (e.1.s = case2PortGroup11.s ∧ e.1.t = case2PortGroup11.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup12Shape : case2PortGroup12.entries.all (fun e => decide (e.1.s = case2PortGroup12.s ∧ e.1.t = case2PortGroup12.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup13Shape : case2PortGroup13.entries.all (fun e => decide (e.1.s = case2PortGroup13.s ∧ e.1.t = case2PortGroup13.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup14Shape : case2PortGroup14.entries.all (fun e => decide (e.1.s = case2PortGroup14.s ∧ e.1.t = case2PortGroup14.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup15Shape : case2PortGroup15.entries.all (fun e => decide (e.1.s = case2PortGroup15.s ∧ e.1.t = case2PortGroup15.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup16Shape : case2PortGroup16.entries.all (fun e => decide (e.1.s = case2PortGroup16.s ∧ e.1.t = case2PortGroup16.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup17Shape : case2PortGroup17.entries.all (fun e => decide (e.1.s = case2PortGroup17.s ∧ e.1.t = case2PortGroup17.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup18Shape : case2PortGroup18.entries.all (fun e => decide (e.1.s = case2PortGroup18.s ∧ e.1.t = case2PortGroup18.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup19Shape : case2PortGroup19.entries.all (fun e => decide (e.1.s = case2PortGroup19.s ∧ e.1.t = case2PortGroup19.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup20Shape : case2PortGroup20.entries.all (fun e => decide (e.1.s = case2PortGroup20.s ∧ e.1.t = case2PortGroup20.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup21Shape : case2PortGroup21.entries.all (fun e => decide (e.1.s = case2PortGroup21.s ∧ e.1.t = case2PortGroup21.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup22Shape : case2PortGroup22.entries.all (fun e => decide (e.1.s = case2PortGroup22.s ∧ e.1.t = case2PortGroup22.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup23Shape : case2PortGroup23.entries.all (fun e => decide (e.1.s = case2PortGroup23.s ∧ e.1.t = case2PortGroup23.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup24Shape : case2PortGroup24.entries.all (fun e => decide (e.1.s = case2PortGroup24.s ∧ e.1.t = case2PortGroup24.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup25Shape : case2PortGroup25.entries.all (fun e => decide (e.1.s = case2PortGroup25.s ∧ e.1.t = case2PortGroup25.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup26Shape : case2PortGroup26.entries.all (fun e => decide (e.1.s = case2PortGroup26.s ∧ e.1.t = case2PortGroup26.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup27Shape : case2PortGroup27.entries.all (fun e => decide (e.1.s = case2PortGroup27.s ∧ e.1.t = case2PortGroup27.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup28Shape : case2PortGroup28.entries.all (fun e => decide (e.1.s = case2PortGroup28.s ∧ e.1.t = case2PortGroup28.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup29Shape : case2PortGroup29.entries.all (fun e => decide (e.1.s = case2PortGroup29.s ∧ e.1.t = case2PortGroup29.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup30Shape : case2PortGroup30.entries.all (fun e => decide (e.1.s = case2PortGroup30.s ∧ e.1.t = case2PortGroup30.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup31Shape : case2PortGroup31.entries.all (fun e => decide (e.1.s = case2PortGroup31.s ∧ e.1.t = case2PortGroup31.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup32Shape : case2PortGroup32.entries.all (fun e => decide (e.1.s = case2PortGroup32.s ∧ e.1.t = case2PortGroup32.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup33Shape : case2PortGroup33.entries.all (fun e => decide (e.1.s = case2PortGroup33.s ∧ e.1.t = case2PortGroup33.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup34Shape : case2PortGroup34.entries.all (fun e => decide (e.1.s = case2PortGroup34.s ∧ e.1.t = case2PortGroup34.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup35Shape : case2PortGroup35.entries.all (fun e => decide (e.1.s = case2PortGroup35.s ∧ e.1.t = case2PortGroup35.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup36Shape : case2PortGroup36.entries.all (fun e => decide (e.1.s = case2PortGroup36.s ∧ e.1.t = case2PortGroup36.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup37Shape : case2PortGroup37.entries.all (fun e => decide (e.1.s = case2PortGroup37.s ∧ e.1.t = case2PortGroup37.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup38Shape : case2PortGroup38.entries.all (fun e => decide (e.1.s = case2PortGroup38.s ∧ e.1.t = case2PortGroup38.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup39Shape : case2PortGroup39.entries.all (fun e => decide (e.1.s = case2PortGroup39.s ∧ e.1.t = case2PortGroup39.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup40Shape : case2PortGroup40.entries.all (fun e => decide (e.1.s = case2PortGroup40.s ∧ e.1.t = case2PortGroup40.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup41Shape : case2PortGroup41.entries.all (fun e => decide (e.1.s = case2PortGroup41.s ∧ e.1.t = case2PortGroup41.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup42Shape : case2PortGroup42.entries.all (fun e => decide (e.1.s = case2PortGroup42.s ∧ e.1.t = case2PortGroup42.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup43Shape : case2PortGroup43.entries.all (fun e => decide (e.1.s = case2PortGroup43.s ∧ e.1.t = case2PortGroup43.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup44Shape : case2PortGroup44.entries.all (fun e => decide (e.1.s = case2PortGroup44.s ∧ e.1.t = case2PortGroup44.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup45Shape : case2PortGroup45.entries.all (fun e => decide (e.1.s = case2PortGroup45.s ∧ e.1.t = case2PortGroup45.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup46Shape : case2PortGroup46.entries.all (fun e => decide (e.1.s = case2PortGroup46.s ∧ e.1.t = case2PortGroup46.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup47Shape : case2PortGroup47.entries.all (fun e => decide (e.1.s = case2PortGroup47.s ∧ e.1.t = case2PortGroup47.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup48Shape : case2PortGroup48.entries.all (fun e => decide (e.1.s = case2PortGroup48.s ∧ e.1.t = case2PortGroup48.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup49Shape : case2PortGroup49.entries.all (fun e => decide (e.1.s = case2PortGroup49.s ∧ e.1.t = case2PortGroup49.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup50Shape : case2PortGroup50.entries.all (fun e => decide (e.1.s = case2PortGroup50.s ∧ e.1.t = case2PortGroup50.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup51Shape : case2PortGroup51.entries.all (fun e => decide (e.1.s = case2PortGroup51.s ∧ e.1.t = case2PortGroup51.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup52Shape : case2PortGroup52.entries.all (fun e => decide (e.1.s = case2PortGroup52.s ∧ e.1.t = case2PortGroup52.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup53Shape : case2PortGroup53.entries.all (fun e => decide (e.1.s = case2PortGroup53.s ∧ e.1.t = case2PortGroup53.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup54Shape : case2PortGroup54.entries.all (fun e => decide (e.1.s = case2PortGroup54.s ∧ e.1.t = case2PortGroup54.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup55Shape : case2PortGroup55.entries.all (fun e => decide (e.1.s = case2PortGroup55.s ∧ e.1.t = case2PortGroup55.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2PortGroup56Shape : case2PortGroup56.entries.all (fun e => decide (e.1.s = case2PortGroup56.s ∧ e.1.t = case2PortGroup56.t ∧ e.1.v ≤ 13)) = true := by decide +kernel

theorem case2GroupsPart0Shape : case2GroupsPart0.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13))) = true := by
  simp only [case2GroupsPart0, List.all_cons, List.all_nil, Bool.true_and, case2PortGroup0Shape, case2PortGroup1Shape, case2PortGroup2Shape, case2PortGroup3Shape, case2PortGroup4Shape, case2PortGroup5Shape, case2PortGroup6Shape, case2PortGroup7Shape, case2PortGroup8Shape, case2PortGroup9Shape, case2PortGroup10Shape, case2PortGroup11Shape, case2PortGroup12Shape, case2PortGroup13Shape, case2PortGroup14Shape, case2PortGroup15Shape]

theorem case2GroupsPart1Shape : case2GroupsPart1.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13))) = true := by
  simp only [case2GroupsPart1, List.all_cons, List.all_nil, Bool.true_and, case2PortGroup16Shape, case2PortGroup17Shape, case2PortGroup18Shape, case2PortGroup19Shape, case2PortGroup20Shape, case2PortGroup21Shape, case2PortGroup22Shape, case2PortGroup23Shape, case2PortGroup24Shape, case2PortGroup25Shape, case2PortGroup26Shape, case2PortGroup27Shape, case2PortGroup28Shape, case2PortGroup29Shape, case2PortGroup30Shape, case2PortGroup31Shape]

theorem case2GroupsPart2Shape : case2GroupsPart2.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13))) = true := by
  simp only [case2GroupsPart2, List.all_cons, List.all_nil, Bool.true_and, case2PortGroup32Shape, case2PortGroup33Shape, case2PortGroup34Shape, case2PortGroup35Shape, case2PortGroup36Shape, case2PortGroup37Shape, case2PortGroup38Shape, case2PortGroup39Shape, case2PortGroup40Shape, case2PortGroup41Shape, case2PortGroup42Shape, case2PortGroup43Shape, case2PortGroup44Shape, case2PortGroup45Shape, case2PortGroup46Shape, case2PortGroup47Shape]

theorem case2GroupsPart3Shape : case2GroupsPart3.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13))) = true := by
  simp only [case2GroupsPart3, List.all_cons, List.all_nil, Bool.true_and, case2PortGroup48Shape, case2PortGroup49Shape, case2PortGroup50Shape, case2PortGroup51Shape, case2PortGroup52Shape, case2PortGroup53Shape, case2PortGroup54Shape, case2PortGroup55Shape, case2PortGroup56Shape]

theorem case2GroupsShape :
    case2Groups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13))) = true := by
  simp only [case2Groups, List.all_append, Bool.true_and, case2GroupsPart0Shape, case2GroupsPart1Shape, case2GroupsPart2Shape, case2GroupsPart3Shape]

theorem case2GroupsLength : case2Groups.length = 57 := by decide

theorem case2RawBlockLength (i r m : ℕ) : (case2RawBlock i r m).length = 57 := by
  simp [case2RawBlock, case2GroupsLength]

def case2GroupBlock (i r m : ℕ) (g : Case2Group) : ℤ :=
  case2RawContraction i r m g +
    if g.s = 4 ∧ g.t = 0 then
      if r ≤ 19 ∧ 0 ≤ m ∧ 0 ≤ 6 then
        case2TopCoeff * (Nat.choose 19 r : ℤ) * (i : ℤ)^(19-r) * 4^0 *
          (Nat.choose (6-0) (m-0) : ℤ)
      else 0
    else 0

theorem case2GroupsShape_at {g : Case2Group} (hg : g ∈ case2Groups) :
    ∀ e ∈ g.entries, e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 13 := by
  have hall := List.all_eq_true.mp case2GroupsShape g hg
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

lemma case2Contraction_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case2Group) (hg : g ∈ case2Groups) :
    case2RawContraction i r m g * case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e =>
        e.2 * case2RowEntryTmp i r m mid x y c f e.1)).sum := by
  have hshape := case2GroupsShape_at hg
  unfold case2RawContraction
  let gfun : Col 16 × ℤ → ℤ := fun e =>
    if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 6 then
      e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
        (Nat.choose (6 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
    else 0
  change List.foldl (fun acc e => acc + gfun e) 0 g.entries *
      case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case2RowEntryTmp i r m mid x y c f e.1)).sum
  have hfold : ∀ (l : List (Col 16 × ℤ)) (z : ℤ),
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
      else 0)).sum) * case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case2RowEntryTmp i r m mid x y c f e.1)).sum
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hs := (hshape e he).1
  have ht := (hshape e he).2.1
  have hv := (hshape e he).2.2
  exact case2Entry_mul_bVal i r m mid x y c f g e.1 e.2 hs ht hv

lemma case2GroupBlock_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case2Group) (hg : g ∈ case2Groups) (hr : r < 9) :
    case2GroupBlock i r m g * case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e => e.2 * case2RowEntryTmp i r m mid x y c f e.1)).sum +
      (if g.s = 4 ∧ g.t = 0 then
        case2TopCoeff * case2RowEntryTmp i r m mid x y c f case2Top else 0) := by
  unfold case2GroupBlock
  rw [add_mul, case2Contraction_mul_bVal i r m mid x y c f g hg]
  by_cases hg70 : g.s = 4 ∧ g.t = 0
  · simp only [hg70, ite_true]
    have htop := case2Entry_mul_bVal i r m mid x y c f g case2Top case2TopCoeff
      (by simp [case2Top, hg70.1]) (by simp [case2Top, hg70.2]) (by simp [case2Top])
    have hr19 : r ≤ 19 := by omega
    simpa [case2Top, hr19, hg70.1, hg70.2] using htop
  · simp [hg70]

theorem case2RawBlock_getD (i r m : ℕ) (gi : Fin case2Groups.length) :
    (case2RawBlock i r m).getD gi.val 0 = case2GroupBlock i r m (case2Groups.get gi) := by
  have hlen : (case2RawBlock i r m).length = case2Groups.length := by
    simp [case2RawBlock]
  have hlt : gi.val < (case2RawBlock i r m).length := by simpa [hlen] using gi.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp [case2RawBlock, case2GroupBlock, List.get_eq_getElem]

theorem case2RowValue_eq_sum_fin (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7)
    (hkey : (⟨i, case2Branch mid, x, y, c, f⟩ : Case2RowKey) ∈
      case2BTable.map Prod.fst) :
    case2RowValue (case2BlockIndex i r m, ⟨i, case2Branch mid, x, y, c, f⟩) =
      ∑ gi : Fin case2Groups.length,
        case2GroupBlock i r m (case2Groups.get gi) *
          case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ (case2Groups.get gi).s (case2Groups.get gi).t := by
  unfold case2RowValue
  rw [case2BLookup_eq _ hkey, case2BlockLookup_raw i r m hi hr hm]
  rw [case2BValue_sparse_fin]
  apply Finset.sum_congr rfl
  intro gi _
  rw [case2RawBlock_getD]

theorem case2TopFilterLen :
    (case2Groups.filter (fun g => decide (g.s = 4 ∧ g.t = 0))).length = 1 := by
  decide

theorem case2TopIndicatorSum (X : ℤ) :
    (case2Groups.map (fun g => if g.s = 4 ∧ g.t = 0 then X else 0)).sum = X := by
  let p : Case2Group → Prop := fun g => g.s = 4 ∧ g.t = 0
  have hite : (List.map (fun g => if g.s = 4 ∧ g.t = 0 then X else 0) case2Groups) =
      List.map (fun a => if p a then (fun _ => X) a else (fun _ => 0) a) case2Groups := rfl
  rw [hite, List.sum_map_ite p (fun _ => X) (fun _ => 0) case2Groups]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp case2TopFilterLen
  have hmem : a ∈ case2Groups.filter (fun g => decide (p g)) := by
    rw [ha]; simp
  have hpa : p a := of_decide_eq_true (List.mem_filter.mp hmem).2
  have hmap1 : (case2Groups.filter (fun g => decide (p g))).map (fun _ => X) = [X] := by
    rw [ha]; simp
  rw [hmap1]
  simp

theorem case2FinSumGet (F : Case2Group → ℤ) :
    (∑ gi : Fin case2Groups.length, F (case2Groups.get gi)) =
      (case2Groups.map F).sum := by
  rw [Fin.sum_univ_def]
  change (List.map (F ∘ case2Groups.get) (List.finRange case2Groups.length)).sum =
    (case2Groups.map F).sum
  rw [← List.map_map, List.map_get_finRange]
