module
public import Conjectures.Erdos.P931.JetThirdWitnessCore
public import Mathlib.Tactic.IntervalCases

/-!
Complete finite reduction of all local multiplicities to the actual
3420 Taylor rows. The row checker is split by an arbitrary interval
of row indices; assembling two checks is just a theorem, not another
large kernel computation.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

theorem weightedCoords_complete (h : ℕ) (z : Coord)
    (hz : z.a+2*z.b+3*z.c < h) : z ∈ weightedCoords h := by
  rcases z with ⟨a,b,c⟩
  change a+2*b+3*c < h at hz
  unfold weightedCoords
  exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩⟩⟩

theorem weightedCoords_sound (h : ℕ) (z : Coord)
    (hz : z ∈ weightedCoords h) : z.a+2*z.b+3*z.c < h := by
  unfold weightedCoords at hz
  obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hc hb ha
  change a+2*b+3*c < h
  omega

theorem localTypes_complete (t : TaylorType)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) : t ∈ localTypes := by
  rcases t with ⟨i,j,x,y⟩
  change i ≤ 1 at hi
  change j ≤ 1 at hj
  change 0 < x at hx
  change 0 < y at hy
  have hb : x ≤ 3 ∧ y ≤ 5 := by
    interval_cases i <;> interval_cases j <;>
      norm_num [TaylorType.threshold] at hh <;>
      split_ifs at hh <;> omega
  unfold localTypes
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hh]⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨x-1,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨y-1,List.mem_range.mpr (by omega), by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ x),Nat.sub_add_cancel (by omega : 1 ≤ y)]⟩⟩⟩⟩

theorem localBlocks_complete (t : TaylorType) (a b : ℕ)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.blockHeight a b) : (a,b) ∈ localBlocks t := by
  have hdx : (1 : ℤ) ≤ (2-(t.i : ℤ))*(t.x : ℤ) := by
    rcases (show t.i = 0 ∨ t.i = 1 by omega) with h|h <;>
      simp [h] <;> omega
  have hdy : (1 : ℤ) ≤ (2-(t.j : ℤ))*(t.y : ℤ) := by
    rcases (show t.j = 0 ∨ t.j = 1 by omega) with h|h <;>
      simp [h] <;> omega
  have ha := mul_le_mul_of_nonneg_right hdx (show (0 : ℤ) ≤ (a : ℤ) by positivity)
  have hb := mul_le_mul_of_nonneg_right hdy (show (0 : ℤ) ≤ (b : ℤ) by positivity)
  have hp : 0 < t.threshold - ((2-(t.i : ℤ))*(t.x : ℤ))*(a : ℤ) -
      ((2-(t.j : ℤ))*(t.y : ℤ))*(b : ℤ) := by
    unfold TaylorType.blockHeight at hh
    omega
  have ha' : a < t.threshold.toNat := by omega
  have hb' : b < t.threshold.toNat := by omega
  unfold localBlocks
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha',
      List.mem_map.mpr ⟨b,List.mem_range.mpr hb',rfl⟩⟩, by simp [hh]⟩

theorem blockHeight_iff (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord) :
    z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀ ↔
      ((2-(t.i : ℤ))*(t.x : ℤ))*(a₀ : ℤ) +
       ((2-(t.j : ℤ))*(t.y : ℤ))*(b₀ : ℤ) +
       (z.a : ℤ)+2*z.b+3*z.c < t.threshold := by
  unfold TaylorType.blockHeight
  omega

structure LocalRow where
  t : TaylorType
  a₀ : ℕ
  b₀ : ℕ
  z : Coord
  deriving DecidableEq, Repr

def localRows : List LocalRow :=
  localTypes.flatMap (fun t =>
    (localBlocks t).flatMap (fun ab =>
      (weightedCoords (t.blockHeight ab.1 ab.2)).map (fun z => ⟨t,ab.1,ab.2,z⟩)))

theorem localRows_count : localRows.length = 3420 := by decide +kernel

theorem localRows_complete (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    ⟨t,a₀,b₀,z⟩ ∈ localRows := by
  unfold localRows
  exact List.mem_flatMap.mpr ⟨t,localTypes_complete t hi hj hx hy hh,
    List.mem_flatMap.mpr ⟨(a₀,b₀),localBlocks_complete t a₀ b₀ hi hj hx hy (by omega),
      List.mem_map.mpr ⟨z,weightedCoords_complete _ z hz,rfl⟩⟩⟩

def TaylorType.p12 (t : TaylorType) : ℤ := (12*t.p).num
def TaylorType.r12 (t : TaylorType) : ℤ := (12*t.r).num

theorem scaledTest :
    localTypes.all (fun t => decide ((t.p12 : ℚ) = 12*t.p ∧ (t.r12 : ℚ) = 12*t.r)) = true := by
  decide +kernel

theorem scaledTypes (t : TaylorType) (ht : t ∈ localTypes) :
    (t.p12 : ℚ) = 12*t.p ∧ (t.r12 : ℚ) = 12*t.r :=
  of_decide_eq_true (List.all_eq_true.mp scaledTest t ht)

def rowValue (gs : List ZJetGroup) (r : LocalRow) : ℤ :=
  exactRowZ gs r.t.i r.t.j r.t.p12 r.t.r12 r.a₀ r.b₀ r.z

def defaultRow : LocalRow := ⟨⟨0,0,1,1⟩,0,0,⟨0,0,0⟩⟩
def localRowAt (i : ℕ) : LocalRow := localRows[i]?.getD defaultRow

/-- Arbitrary bounded windows. The proof of joining two windows uses
only the two prior Boolean equalities. -/
def rangeCheck (f : ℕ → Bool) (s n : ℕ) : Bool :=
  (List.range n).all (fun j => f (s+j))

theorem rangeCheck_sound (f : ℕ → Bool) (s n : ℕ) (h : rangeCheck f s n = true)
    (j : ℕ) (hj : j < n) : f (s+j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem rangeCheck_join (f : ℕ → Bool) (s n m : ℕ)
    (h₁ : rangeCheck f s n = true) (h₂ : rangeCheck f (s+n) m = true) :
    rangeCheck f s (n+m) = true := by
  unfold rangeCheck
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · exact rangeCheck_sound f s n h₁ j h
  · have hsub : j-n < m := by omega
    have hh := rangeCheck_sound f (s+n) m h₂ (j-n) hsub
    rwa [show s+n+(j-n) = s+j by omega] at hh

def checkRows (gs : List ZJetGroup) (start n : ℕ) : Bool :=
  rangeCheck (fun i => decide (rowValue gs (localRowAt i) = 0)) start n

theorem checkRows_join (gs : List ZJetGroup) (s n m : ℕ)
    (h₁ : checkRows gs s n = true) (h₂ : checkRows gs (s+n) m = true) :
    checkRows gs s (n+m) = true :=
  rangeCheck_join _ s n m h₁ h₂

theorem localRowAt_mem (r : LocalRow) (hr : r ∈ localRows) :
    ∃ i < localRows.length, localRowAt i = r := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i,hi,?_⟩
  unfold localRowAt
  rw [List.getElem?_eq_getElem hi]
  exact he

theorem checkRows_all_sound (gs : List ZJetGroup)
    (hc : checkRows gs 0 3420 = true) (r : LocalRow) (hr : r ∈ localRows) :
    rowValue gs r = 0 := by
  obtain ⟨i,hi,he⟩ := localRowAt_mem r hr
  rw [localRows_count] at hi
  have hh := rangeCheck_sound (fun i => decide (rowValue gs (localRowAt i) = 0)) 0 3420 hc i hi
  simp only [zero_add, he] at hh
  exact of_decide_eq_true hh

/-- Full low-weight coefficient vanishing at every possible shared
marker, from ONE witness and ONE complete check of its local rows. -/
theorem allTaylor_sound (gs : List ZJetGroup)
    (hgs : ∀ g ∈ gs, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19)
    (hc : checkRows gs 0 3420 = true)
    (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    coeff3 (coeff2 (fullExpansion (gs.map ZJetGroup.toQ) t.i t.j t.p t.r) a₀ b₀)
      z.a z.b z.c = 0 := by
  have ht := localTypes_complete t hi hj hx hy hh
  have hscale := scaledTypes t ht
  have hrow := checkRows_all_sound gs hc ⟨t,a₀,b₀,z⟩
    (localRows_complete t a₀ b₀ z hi hj hx hy hh hz)
  have hs := exactRowZ_sound gs t.i t.j t.p12 t.r12 t.p t.r
    hscale.1 hscale.2 hgs a₀ b₀ z hrow
  push_cast at hs
  exact hs

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.localRows_complete
#print axioms Conjectures.Erdos.P931.JetThirdCore.scaledTypes
#print axioms Conjectures.Erdos.P931.JetThirdCore.checkRows_join
#print axioms Conjectures.Erdos.P931.JetThirdCore.allTaylor_sound
