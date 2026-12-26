module
public import Erdos931.FourThree.Case3.Source.FourThreeCase3Source
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

@[expose] public section
open Conjectures.Erdos.P931.FourThree
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace Conjectures.Erdos.P931.FourThree

def case3RowEntryTmp (i r m : ℕ) (mid : Bool) (x y c f : ℕ) (a : Col 20) : ℤ :=
  let p := a.v / 2
  let η : ℤ := 4 * (i : ℤ)^3 - 20 * (i : ℤ)
  let η8 := η / 8
  let y' : ℤ := if mid then -2 * (y : ℤ) else (y : ℤ)
  if r ≤ a.u ∧ p ≤ m ∧ f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f then
    (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^p *
      (Nat.choose (5 - p) (m - p) : ℤ) * η8^a.s * (η * η / 8)^a.t *
      (Nat.choose a.t f : ℤ) * (Nat.choose a.s (c + f - a.t) : ℤ) *
      y'^(a.s + a.t - c - f) * (x : ℤ)^(20 - a.s - 2 * a.t + 2 * f)
  else 0

lemma case3Entry_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case3Group) (a : Col 20) (coeff : ℤ)
    (ha_s : a.s = g.s) (ha_t : a.t = g.t) (ha_vle : a.v ≤ 11) :
    (if r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 5 then
        coeff * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^(a.v / 2) *
          (Nat.choose (5 - a.v / 2) (m - a.v / 2) : ℤ)
      else 0) * case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ g.s g.t =
      coeff * case3RowEntryTmp i r m mid x y c f a := by
  rw [← ha_s, ← ha_t]
  have hq5 : a.v / 2 ≤ 5 := by omega
  have hrt : (f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f) ↔
      (f ≤ a.t ∧ a.t ≤ c + f ∧ c ≤ a.s + a.t - f) := by omega
  by_cases hl : r ≤ a.u ∧ a.v / 2 ≤ m
  · by_cases hr : f ≤ a.t ∧ a.t ≤ c + f ∧ c ≤ a.s + a.t - f
    · have hr0 : f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f := hrt.mpr hr
      have hsub : c - (a.t - f) = c + f - a.t := by omega
      cases mid <;>
        simp [case3RowEntryTmp, case3BVal, case3Branch, hl.1, hl.2, hr.1, hr.2.1, hr.2.2,
          hr0.1, hr0.2.1, hr0.2.2, hq5, hsub] <;>
        ring
    · have hr0 : ¬(f ≤ a.t ∧ a.t - f ≤ c ∧ c ≤ a.s + a.t - f) := by omega
      cases mid <;>
        simp [case3RowEntryTmp, case3BVal, case3Branch, hl.1, hl.2, hr, hr0, hq5]
  · have hl3 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ a.v / 2 ≤ 5) := by omega
    have hl0 : ¬(r ≤ a.u ∧ a.v / 2 ≤ m ∧ f ≤ a.t ∧ a.t ≤ c + f ∧
        c ≤ a.s + a.t - f) := by omega
    cases mid <;>
      simp [case3RowEntryTmp, case3BVal, case3Branch, hl, hl3, hl0]

lemma case3LookupB_eq_of_mem {l : List (Case3RowKey × List (ℕ × ℤ))}
    (hn : (l.map Prod.fst).Nodup) {k : Case3RowKey} {v : List (ℕ × ℤ)}
    (h : (k, v) ∈ l) : case3LookupB l k = v := by
  induction l generalizing k v with
  | nil => simp at h
  | cons e es ih =>
    rcases e with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq
      simp [case3LookupB]
    · have hne : k0 ≠ k := by
        intro hk
        apply hn.1
        exact List.mem_map.mpr ⟨(k, v), hmem, by simp [hk]⟩
      simp [case3LookupB, hne]
      exact ih hn.2 hmem

lemma case3BLookup_eq (k : Case3RowKey) (hk : k ∈ case3BTable.map Prod.fst) :
    case3LookupB case3BTable k = case3BSparse k := by
  obtain ⟨e, he, hk'⟩ := List.mem_map.mp hk
  rcases e with ⟨k', v⟩
  simp only at hk'
  subst k'
  have hval := case3LookupB_eq_of_mem case3BKeysNodup he
  rw [hval]
  have hall := List.all_eq_true.mp case3BTableValid (k, v) he
  exact of_decide_eq_true hall

lemma case3Foldl_filterMap_zero (l : List ℕ) (g h : ℕ → ℤ) (acc : ℤ) :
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

lemma case3BValue_sparse_fin (k : Case3RowKey) (cs : List ℤ) :
    case3BValue (case3BSparse k) cs =
      ∑ gi : Fin case3Groups.length,
        cs.getD gi.val 0 * case3BVal k (case3Groups.get gi).s (case3Groups.get gi).t := by
  unfold case3BValue case3BSparse
  rw [case3Foldl_filterMap_zero (List.range case3Groups.length)
    (fun gi => case3BVal k (case3Groups.getD gi ⟨0,0,[]⟩).s (case3Groups.getD gi ⟨0,0,[]⟩).t)
    (fun gi => cs.getD gi 0) 0]
  rw [Fin.sum_univ_def]
  set f : ℕ → ℤ := fun gi =>
    cs.getD gi 0 * case3BVal k (case3Groups.getD gi ⟨0,0,[]⟩).s
      (case3Groups.getD gi ⟨0,0,[]⟩).t
  have hfold : List.foldl (fun acc i => acc + f i) (0 : ℤ)
      (List.range case3Groups.length) =
      ((List.range case3Groups.length).map f).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
  rw [hfold]
  apply congrArg List.sum
  have hfr : List.map Fin.val (List.finRange case3Groups.length) =
      List.range case3Groups.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
      simp
  rw [← hfr, List.map_map]
  apply List.map_congr_left
  intro gi hgi
  simp only [List.mem_finRange] at hgi
  change cs.getD gi.val 0 * case3BVal k (case3Groups.getD gi.val ⟨0,0,[]⟩).s
      (case3Groups.getD gi.val ⟨0,0,[]⟩).t =
    cs.getD gi.val 0 * case3BVal k (case3Groups.get gi).s (case3Groups.get gi).t
  rw [List.getD_eq_getElem _ _ gi.isLt]
  simp [List.get_eq_getElem]

theorem case3PortGroup0Shape : case3PortGroup0.entries.all (fun e => decide (e.1.s = case3PortGroup0.s ∧ e.1.t = case3PortGroup0.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup1Shape : case3PortGroup1.entries.all (fun e => decide (e.1.s = case3PortGroup1.s ∧ e.1.t = case3PortGroup1.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup2Shape : case3PortGroup2.entries.all (fun e => decide (e.1.s = case3PortGroup2.s ∧ e.1.t = case3PortGroup2.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup3Shape : case3PortGroup3.entries.all (fun e => decide (e.1.s = case3PortGroup3.s ∧ e.1.t = case3PortGroup3.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup4Shape : case3PortGroup4.entries.all (fun e => decide (e.1.s = case3PortGroup4.s ∧ e.1.t = case3PortGroup4.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup5Shape : case3PortGroup5.entries.all (fun e => decide (e.1.s = case3PortGroup5.s ∧ e.1.t = case3PortGroup5.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup6Shape : case3PortGroup6.entries.all (fun e => decide (e.1.s = case3PortGroup6.s ∧ e.1.t = case3PortGroup6.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup7Shape : case3PortGroup7.entries.all (fun e => decide (e.1.s = case3PortGroup7.s ∧ e.1.t = case3PortGroup7.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup8Shape : case3PortGroup8.entries.all (fun e => decide (e.1.s = case3PortGroup8.s ∧ e.1.t = case3PortGroup8.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup9Shape : case3PortGroup9.entries.all (fun e => decide (e.1.s = case3PortGroup9.s ∧ e.1.t = case3PortGroup9.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup10Shape : case3PortGroup10.entries.all (fun e => decide (e.1.s = case3PortGroup10.s ∧ e.1.t = case3PortGroup10.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup11Shape : case3PortGroup11.entries.all (fun e => decide (e.1.s = case3PortGroup11.s ∧ e.1.t = case3PortGroup11.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup12Shape : case3PortGroup12.entries.all (fun e => decide (e.1.s = case3PortGroup12.s ∧ e.1.t = case3PortGroup12.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup13Shape : case3PortGroup13.entries.all (fun e => decide (e.1.s = case3PortGroup13.s ∧ e.1.t = case3PortGroup13.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup14Shape : case3PortGroup14.entries.all (fun e => decide (e.1.s = case3PortGroup14.s ∧ e.1.t = case3PortGroup14.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup15Shape : case3PortGroup15.entries.all (fun e => decide (e.1.s = case3PortGroup15.s ∧ e.1.t = case3PortGroup15.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup16Shape : case3PortGroup16.entries.all (fun e => decide (e.1.s = case3PortGroup16.s ∧ e.1.t = case3PortGroup16.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup17Shape : case3PortGroup17.entries.all (fun e => decide (e.1.s = case3PortGroup17.s ∧ e.1.t = case3PortGroup17.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup18Shape : case3PortGroup18.entries.all (fun e => decide (e.1.s = case3PortGroup18.s ∧ e.1.t = case3PortGroup18.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup19Shape : case3PortGroup19.entries.all (fun e => decide (e.1.s = case3PortGroup19.s ∧ e.1.t = case3PortGroup19.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup20Shape : case3PortGroup20.entries.all (fun e => decide (e.1.s = case3PortGroup20.s ∧ e.1.t = case3PortGroup20.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup21Shape : case3PortGroup21.entries.all (fun e => decide (e.1.s = case3PortGroup21.s ∧ e.1.t = case3PortGroup21.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup22Shape : case3PortGroup22.entries.all (fun e => decide (e.1.s = case3PortGroup22.s ∧ e.1.t = case3PortGroup22.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup23Shape : case3PortGroup23.entries.all (fun e => decide (e.1.s = case3PortGroup23.s ∧ e.1.t = case3PortGroup23.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup24Shape : case3PortGroup24.entries.all (fun e => decide (e.1.s = case3PortGroup24.s ∧ e.1.t = case3PortGroup24.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup25Shape : case3PortGroup25.entries.all (fun e => decide (e.1.s = case3PortGroup25.s ∧ e.1.t = case3PortGroup25.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup26Shape : case3PortGroup26.entries.all (fun e => decide (e.1.s = case3PortGroup26.s ∧ e.1.t = case3PortGroup26.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup27Shape : case3PortGroup27.entries.all (fun e => decide (e.1.s = case3PortGroup27.s ∧ e.1.t = case3PortGroup27.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup28Shape : case3PortGroup28.entries.all (fun e => decide (e.1.s = case3PortGroup28.s ∧ e.1.t = case3PortGroup28.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup29Shape : case3PortGroup29.entries.all (fun e => decide (e.1.s = case3PortGroup29.s ∧ e.1.t = case3PortGroup29.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup30Shape : case3PortGroup30.entries.all (fun e => decide (e.1.s = case3PortGroup30.s ∧ e.1.t = case3PortGroup30.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup31Shape : case3PortGroup31.entries.all (fun e => decide (e.1.s = case3PortGroup31.s ∧ e.1.t = case3PortGroup31.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup32Shape : case3PortGroup32.entries.all (fun e => decide (e.1.s = case3PortGroup32.s ∧ e.1.t = case3PortGroup32.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup33Shape : case3PortGroup33.entries.all (fun e => decide (e.1.s = case3PortGroup33.s ∧ e.1.t = case3PortGroup33.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup34Shape : case3PortGroup34.entries.all (fun e => decide (e.1.s = case3PortGroup34.s ∧ e.1.t = case3PortGroup34.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup35Shape : case3PortGroup35.entries.all (fun e => decide (e.1.s = case3PortGroup35.s ∧ e.1.t = case3PortGroup35.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup36Shape : case3PortGroup36.entries.all (fun e => decide (e.1.s = case3PortGroup36.s ∧ e.1.t = case3PortGroup36.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup37Shape : case3PortGroup37.entries.all (fun e => decide (e.1.s = case3PortGroup37.s ∧ e.1.t = case3PortGroup37.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup38Shape : case3PortGroup38.entries.all (fun e => decide (e.1.s = case3PortGroup38.s ∧ e.1.t = case3PortGroup38.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup39Shape : case3PortGroup39.entries.all (fun e => decide (e.1.s = case3PortGroup39.s ∧ e.1.t = case3PortGroup39.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup40Shape : case3PortGroup40.entries.all (fun e => decide (e.1.s = case3PortGroup40.s ∧ e.1.t = case3PortGroup40.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup41Shape : case3PortGroup41.entries.all (fun e => decide (e.1.s = case3PortGroup41.s ∧ e.1.t = case3PortGroup41.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup42Shape : case3PortGroup42.entries.all (fun e => decide (e.1.s = case3PortGroup42.s ∧ e.1.t = case3PortGroup42.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup43Shape : case3PortGroup43.entries.all (fun e => decide (e.1.s = case3PortGroup43.s ∧ e.1.t = case3PortGroup43.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup44Shape : case3PortGroup44.entries.all (fun e => decide (e.1.s = case3PortGroup44.s ∧ e.1.t = case3PortGroup44.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup45Shape : case3PortGroup45.entries.all (fun e => decide (e.1.s = case3PortGroup45.s ∧ e.1.t = case3PortGroup45.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup46Shape : case3PortGroup46.entries.all (fun e => decide (e.1.s = case3PortGroup46.s ∧ e.1.t = case3PortGroup46.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup47Shape : case3PortGroup47.entries.all (fun e => decide (e.1.s = case3PortGroup47.s ∧ e.1.t = case3PortGroup47.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup48Shape : case3PortGroup48.entries.all (fun e => decide (e.1.s = case3PortGroup48.s ∧ e.1.t = case3PortGroup48.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup49Shape : case3PortGroup49.entries.all (fun e => decide (e.1.s = case3PortGroup49.s ∧ e.1.t = case3PortGroup49.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup50Shape : case3PortGroup50.entries.all (fun e => decide (e.1.s = case3PortGroup50.s ∧ e.1.t = case3PortGroup50.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup51Shape : case3PortGroup51.entries.all (fun e => decide (e.1.s = case3PortGroup51.s ∧ e.1.t = case3PortGroup51.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup52Shape : case3PortGroup52.entries.all (fun e => decide (e.1.s = case3PortGroup52.s ∧ e.1.t = case3PortGroup52.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup53Shape : case3PortGroup53.entries.all (fun e => decide (e.1.s = case3PortGroup53.s ∧ e.1.t = case3PortGroup53.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup54Shape : case3PortGroup54.entries.all (fun e => decide (e.1.s = case3PortGroup54.s ∧ e.1.t = case3PortGroup54.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup55Shape : case3PortGroup55.entries.all (fun e => decide (e.1.s = case3PortGroup55.s ∧ e.1.t = case3PortGroup55.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup56Shape : case3PortGroup56.entries.all (fun e => decide (e.1.s = case3PortGroup56.s ∧ e.1.t = case3PortGroup56.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup57Shape : case3PortGroup57.entries.all (fun e => decide (e.1.s = case3PortGroup57.s ∧ e.1.t = case3PortGroup57.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup58Shape : case3PortGroup58.entries.all (fun e => decide (e.1.s = case3PortGroup58.s ∧ e.1.t = case3PortGroup58.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup59Shape : case3PortGroup59.entries.all (fun e => decide (e.1.s = case3PortGroup59.s ∧ e.1.t = case3PortGroup59.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup60Shape : case3PortGroup60.entries.all (fun e => decide (e.1.s = case3PortGroup60.s ∧ e.1.t = case3PortGroup60.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup61Shape : case3PortGroup61.entries.all (fun e => decide (e.1.s = case3PortGroup61.s ∧ e.1.t = case3PortGroup61.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup62Shape : case3PortGroup62.entries.all (fun e => decide (e.1.s = case3PortGroup62.s ∧ e.1.t = case3PortGroup62.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup63Shape : case3PortGroup63.entries.all (fun e => decide (e.1.s = case3PortGroup63.s ∧ e.1.t = case3PortGroup63.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup64Shape : case3PortGroup64.entries.all (fun e => decide (e.1.s = case3PortGroup64.s ∧ e.1.t = case3PortGroup64.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup65Shape : case3PortGroup65.entries.all (fun e => decide (e.1.s = case3PortGroup65.s ∧ e.1.t = case3PortGroup65.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup66Shape : case3PortGroup66.entries.all (fun e => decide (e.1.s = case3PortGroup66.s ∧ e.1.t = case3PortGroup66.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup67Shape : case3PortGroup67.entries.all (fun e => decide (e.1.s = case3PortGroup67.s ∧ e.1.t = case3PortGroup67.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup68Shape : case3PortGroup68.entries.all (fun e => decide (e.1.s = case3PortGroup68.s ∧ e.1.t = case3PortGroup68.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup69Shape : case3PortGroup69.entries.all (fun e => decide (e.1.s = case3PortGroup69.s ∧ e.1.t = case3PortGroup69.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup70Shape : case3PortGroup70.entries.all (fun e => decide (e.1.s = case3PortGroup70.s ∧ e.1.t = case3PortGroup70.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup71Shape : case3PortGroup71.entries.all (fun e => decide (e.1.s = case3PortGroup71.s ∧ e.1.t = case3PortGroup71.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup72Shape : case3PortGroup72.entries.all (fun e => decide (e.1.s = case3PortGroup72.s ∧ e.1.t = case3PortGroup72.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup73Shape : case3PortGroup73.entries.all (fun e => decide (e.1.s = case3PortGroup73.s ∧ e.1.t = case3PortGroup73.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup74Shape : case3PortGroup74.entries.all (fun e => decide (e.1.s = case3PortGroup74.s ∧ e.1.t = case3PortGroup74.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup75Shape : case3PortGroup75.entries.all (fun e => decide (e.1.s = case3PortGroup75.s ∧ e.1.t = case3PortGroup75.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup76Shape : case3PortGroup76.entries.all (fun e => decide (e.1.s = case3PortGroup76.s ∧ e.1.t = case3PortGroup76.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup77Shape : case3PortGroup77.entries.all (fun e => decide (e.1.s = case3PortGroup77.s ∧ e.1.t = case3PortGroup77.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup78Shape : case3PortGroup78.entries.all (fun e => decide (e.1.s = case3PortGroup78.s ∧ e.1.t = case3PortGroup78.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup79Shape : case3PortGroup79.entries.all (fun e => decide (e.1.s = case3PortGroup79.s ∧ e.1.t = case3PortGroup79.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup80Shape : case3PortGroup80.entries.all (fun e => decide (e.1.s = case3PortGroup80.s ∧ e.1.t = case3PortGroup80.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup81Shape : case3PortGroup81.entries.all (fun e => decide (e.1.s = case3PortGroup81.s ∧ e.1.t = case3PortGroup81.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup82Shape : case3PortGroup82.entries.all (fun e => decide (e.1.s = case3PortGroup82.s ∧ e.1.t = case3PortGroup82.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3PortGroup83Shape : case3PortGroup83.entries.all (fun e => decide (e.1.s = case3PortGroup83.s ∧ e.1.t = case3PortGroup83.t ∧ e.1.v ≤ 11)) = true := by decide +kernel

theorem case3GroupsPart0Shape : case3GroupsPart0.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart0, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup0Shape, case3PortGroup1Shape, case3PortGroup2Shape, case3PortGroup3Shape, case3PortGroup4Shape, case3PortGroup5Shape, case3PortGroup6Shape, case3PortGroup7Shape]

theorem case3GroupsPart1Shape : case3GroupsPart1.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart1, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup8Shape, case3PortGroup9Shape, case3PortGroup10Shape, case3PortGroup11Shape, case3PortGroup12Shape, case3PortGroup13Shape, case3PortGroup14Shape, case3PortGroup15Shape]

theorem case3GroupsPart2Shape : case3GroupsPart2.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart2, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup16Shape, case3PortGroup17Shape, case3PortGroup18Shape, case3PortGroup19Shape, case3PortGroup20Shape, case3PortGroup21Shape, case3PortGroup22Shape, case3PortGroup23Shape]

theorem case3GroupsPart3Shape : case3GroupsPart3.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart3, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup24Shape, case3PortGroup25Shape, case3PortGroup26Shape, case3PortGroup27Shape, case3PortGroup28Shape, case3PortGroup29Shape, case3PortGroup30Shape, case3PortGroup31Shape]

theorem case3GroupsPart4Shape : case3GroupsPart4.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart4, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup32Shape, case3PortGroup33Shape, case3PortGroup34Shape, case3PortGroup35Shape, case3PortGroup36Shape, case3PortGroup37Shape, case3PortGroup38Shape, case3PortGroup39Shape]

theorem case3GroupsPart5Shape : case3GroupsPart5.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart5, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup40Shape, case3PortGroup41Shape, case3PortGroup42Shape, case3PortGroup43Shape, case3PortGroup44Shape, case3PortGroup45Shape, case3PortGroup46Shape, case3PortGroup47Shape]

theorem case3GroupsPart6Shape : case3GroupsPart6.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart6, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup48Shape, case3PortGroup49Shape, case3PortGroup50Shape, case3PortGroup51Shape, case3PortGroup52Shape, case3PortGroup53Shape, case3PortGroup54Shape, case3PortGroup55Shape]

theorem case3GroupsPart7Shape : case3GroupsPart7.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart7, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup56Shape, case3PortGroup57Shape, case3PortGroup58Shape, case3PortGroup59Shape, case3PortGroup60Shape, case3PortGroup61Shape, case3PortGroup62Shape, case3PortGroup63Shape]

theorem case3GroupsPart8Shape : case3GroupsPart8.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart8, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup64Shape, case3PortGroup65Shape, case3PortGroup66Shape, case3PortGroup67Shape, case3PortGroup68Shape, case3PortGroup69Shape, case3PortGroup70Shape, case3PortGroup71Shape]

theorem case3GroupsPart9Shape : case3GroupsPart9.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart9, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup72Shape, case3PortGroup73Shape, case3PortGroup74Shape, case3PortGroup75Shape, case3PortGroup76Shape, case3PortGroup77Shape, case3PortGroup78Shape, case3PortGroup79Shape]

theorem case3GroupsPart10Shape : case3GroupsPart10.all (fun g => g.entries.all (fun e => decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3GroupsPart10, List.all_cons, List.all_nil, Bool.true_and, case3PortGroup80Shape, case3PortGroup81Shape, case3PortGroup82Shape, case3PortGroup83Shape]

theorem case3GroupsShape :
    case3Groups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case3Groups, List.all_append, Bool.true_and, case3GroupsPart0Shape, case3GroupsPart1Shape, case3GroupsPart2Shape, case3GroupsPart3Shape, case3GroupsPart4Shape, case3GroupsPart5Shape, case3GroupsPart6Shape, case3GroupsPart7Shape, case3GroupsPart8Shape, case3GroupsPart9Shape, case3GroupsPart10Shape]

theorem case3GroupsLength : case3Groups.length = 84 := by decide

theorem case3RawBlockLength (i r m : ℕ) : (case3RawBlock i r m).length = 84 := by
  simp [case3RawBlock, case3GroupsLength]

def case3GroupBlock (i r m : ℕ) (g : Case3Group) : ℤ :=
  case3RawContraction i r m g +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 22 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case3TopCoeff * (Nat.choose 22 r : ℤ) * (i : ℤ)^(22-r) * 4^0 *
          (Nat.choose (5-0) (m-0) : ℤ)
      else 0
    else 0

theorem case3GroupsShape_at {g : Case3Group} (hg : g ∈ case3Groups) :
    ∀ e ∈ g.entries, e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11 := by
  have hall := List.all_eq_true.mp case3GroupsShape g hg
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

lemma case3Contraction_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case3Group) (hg : g ∈ case3Groups) :
    case3RawContraction i r m g * case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e =>
        e.2 * case3RowEntryTmp i r m mid x y c f e.1)).sum := by
  have hshape := case3GroupsShape_at hg
  unfold case3RawContraction
  let gfun : Col 20 × ℤ → ℤ := fun e =>
    if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 5 then
      e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
        (Nat.choose (5 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
    else 0
  change List.foldl (fun acc e => acc + gfun e) 0 g.entries *
      case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case3RowEntryTmp i r m mid x y c f e.1)).sum
  have hfold : ∀ (l : List (Col 20 × ℤ)) (z : ℤ),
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
      if r ≤ e.1.u ∧ e.1.v / 2 ≤ m ∧ e.1.v / 2 ≤ 5 then
        e.2 * (Nat.choose e.1.u r : ℤ) * (i : ℤ)^(e.1.u - r) * 4^(e.1.v / 2) *
          (Nat.choose (5 - e.1.v / 2) (m - e.1.v / 2) : ℤ)
      else 0)).sum) * case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ g.s g.t =
    (g.entries.map (fun e => e.2 * case3RowEntryTmp i r m mid x y c f e.1)).sum
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hs := (hshape e he).1
  have ht := (hshape e he).2.1
  have hv := (hshape e he).2.2
  exact case3Entry_mul_bVal i r m mid x y c f g e.1 e.2 hs ht hv

lemma case3GroupBlock_mul_bVal (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (g : Case3Group) (hg : g ∈ case3Groups) (hr : r < 11) :
    case3GroupBlock i r m g * case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ g.s g.t =
      (g.entries.map (fun e => e.2 * case3RowEntryTmp i r m mid x y c f e.1)).sum +
      (if g.s = 6 ∧ g.t = 0 then
        case3TopCoeff * case3RowEntryTmp i r m mid x y c f case3Top else 0) := by
  unfold case3GroupBlock
  rw [add_mul, case3Contraction_mul_bVal i r m mid x y c f g hg]
  by_cases hg70 : g.s = 6 ∧ g.t = 0
  · simp only [hg70, ite_true]
    have htop := case3Entry_mul_bVal i r m mid x y c f g case3Top case3TopCoeff
      (by simp [case3Top, hg70.1]) (by simp [case3Top, hg70.2]) (by simp [case3Top])
    have hr22 : r ≤ 22 := by omega
    simpa [case3Top, hr22, hg70.1, hg70.2] using htop
  · simp [hg70]

theorem case3RawBlock_getD (i r m : ℕ) (gi : Fin case3Groups.length) :
    (case3RawBlock i r m).getD gi.val 0 = case3GroupBlock i r m (case3Groups.get gi) := by
  have hlen : (case3RawBlock i r m).length = case3Groups.length := by
    simp [case3RawBlock]
  have hlt : gi.val < (case3RawBlock i r m).length := by simpa [hlen] using gi.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp [case3RawBlock, case3GroupBlock, List.get_eq_getElem]

theorem case3RowValue_eq_sum_fin (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 6)
    (hkey : (⟨i, case3Branch mid, x, y, c, f⟩ : Case3RowKey) ∈
      case3BTable.map Prod.fst) :
    case3RowValue (case3BlockIndex i r m, ⟨i, case3Branch mid, x, y, c, f⟩) =
      ∑ gi : Fin case3Groups.length,
        case3GroupBlock i r m (case3Groups.get gi) *
          case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ (case3Groups.get gi).s (case3Groups.get gi).t := by
  unfold case3RowValue
  rw [case3BLookup_eq _ hkey, case3BlockLookup_raw i r m hi hr hm]
  rw [case3BValue_sparse_fin]
  apply Finset.sum_congr rfl
  intro gi _
  rw [case3RawBlock_getD]

theorem case3TopFilterLen :
    (case3Groups.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length = 1 := by
  decide

theorem case3TopIndicatorSum (X : ℤ) :
    (case3Groups.map (fun g => if g.s = 6 ∧ g.t = 0 then X else 0)).sum = X := by
  let p : Case3Group → Prop := fun g => g.s = 6 ∧ g.t = 0
  have hite : (List.map (fun g => if g.s = 6 ∧ g.t = 0 then X else 0) case3Groups) =
      List.map (fun a => if p a then (fun _ => X) a else (fun _ => 0) a) case3Groups := rfl
  rw [hite, List.sum_map_ite p (fun _ => X) (fun _ => 0) case3Groups]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp case3TopFilterLen
  have hmem : a ∈ case3Groups.filter (fun g => decide (p g)) := by
    rw [ha]; simp
  have hpa : p a := of_decide_eq_true (List.mem_filter.mp hmem).2
  have hmap1 : (case3Groups.filter (fun g => decide (p g))).map (fun _ => X) = [X] := by
    rw [ha]; simp
  rw [hmap1]
  simp

theorem case3FinSumGet (F : Case3Group → ℤ) :
    (∑ gi : Fin case3Groups.length, F (case3Groups.get gi)) =
      (case3Groups.map F).sum := by
  rw [Fin.sum_univ_def]
  change (List.map (F ∘ case3Groups.get) (List.finRange case3Groups.length)).sum =
    (case3Groups.map F).sum
  rw [← List.map_map, List.map_get_finRange]
