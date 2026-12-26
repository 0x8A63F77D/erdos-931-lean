module
public import Erdos931.Foundations.SeriesMarkedResidue
public import Erdos931.Geometry.Projective.SeriesPoleLeading

@[expose] public section

/-!
# General first-order interpolation: actual polynomial and coefficients

No target length, parity reduction, arithmetic table or prime is built
into this module. The same supported columns, distinguished top term
and coefficients are used in the Laurent evaluation and global
rational n-differential.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open scoped LaurentSeries BigOperators
open Finset
noncomputable section

variable {K : Type*} [Field K]

structure Col (n : ℕ) where
  u : ℕ
  v : ℕ
  s : ℕ
  bound : s ≤ n

variable {n : ℕ} {ι : Type*}

def mono {R : Type*} [CommSemiring R] (c : Col n) (X Y Z : R) : R :=
  X^c.u * Y^c.v * Z^c.s

def clearedMono {R : Type*} [CommSemiring R] (c : Col n) (X Y o p : R) : R :=
  o^(n-c.s) * (X^c.u * Y^c.v) * p^c.s

def eval {R : Type*} [CommSemiring R] (s : Finset ι) (w : ι → R) (c : ι → Col n)
    (X Y Z : R) : R := ∑ i ∈ s, w i * mono (c i) X Y Z

def clearedEval {R : Type*} [CommSemiring R] (s : Finset ι) (w : ι → R) (c : ι → Col n)
    (X Y o p : R) : R := ∑ i ∈ s, w i * clearedMono (c i) X Y o p

/-- S^n is actually cleared against the ratio; at zeros of o the
cleared expression, not an independently assumed quotient, is used. -/
theorem clearMono {R : Type*} [Field R] (c : Col n) (X Y o p : R) (ho : o ≠ 0) :
    o^n * mono c X Y (p/o) = clearedMono c X Y o p := by
  have hr : o * (p/o) = p := mul_div_cancel₀ p ho
  unfold mono clearedMono
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel c.bound,pow_add]
  conv_rhs =>
    rhs
    rw [← hr,mul_pow]
  ring

theorem clearEval {R : Type*} [Field R] (s : Finset ι) (w : ι → R) (c : ι → Col n)
    (X Y o p : R) (ho : o ≠ 0) :
    o^n * eval s w c X Y (p/o) = clearedEval s w c X Y o p := by
  unfold eval clearedEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,clearMono (c i) X Y o p ho]

def withTop (s : Finset ι) : Finset (Option ι) :=
  ⟨none ::ₘ (s.val.map some), by
    rw [Multiset.nodup_cons]
    exact ⟨by simp,s.nodup.map (Option.some_injective ι)⟩⟩

def plus {α : Type*} (u : α) (l : ι → α) : Option ι → α
  | none => u
  | some i => l i

theorem withTopSum {R : Type*} [AddCommMonoid R] (s : Finset ι) (v : Option ι → R) :
    ∑ i ∈ withTop s, v i = v none + ∑ i ∈ s, v (some i) := by
  simp only [withTop,Finset.sum,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map,Function.comp_def]

theorem lower {m n' : ℤ} {X : LS K} (h : jetOrder n' X) (hm : m ≤ n') :
    jetOrder m X := fun j hj => h j (lt_of_lt_of_le hj hm)

theorem orderAdd {m : ℤ} {X Y : LS K} (hx : jetOrder m X) (hy : jetOrder m Y) :
    jetOrder m (X+Y) := by
  intro j hj
  rw [HahnSeries.coeff_add,hx j hj,hy j hj,add_zero]

theorem orderSum {m : ℤ} (s : Finset ι) (v : ι → LS K)
    (h : ∀ a ∈ s, jetOrder m (v a)) : jetOrder m (∑ a ∈ s,v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact jetOrder_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAdd (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem constantAlg (c : K) : algebraMap K (LS K) c = seriesConstant c := by
  rw [LaurentSeries.algebraMap_apply]
  rfl

theorem localRegularDerivative {X : LS K} (hx : jetOrder 0 X) :
    jetOrder 0 (LaurentSeries.derivative K X) := by
  intro j hj
  rw [coeff_derivative_laurent]
  by_cases e : j+1 = 0
  · simp [e]
  rw [hx _ (by omega),mul_zero]

def labelWeight [DecidableEq K] (I : Finset K) (i : K) : K :=
  ∏ j ∈ I.erase i, (i-j)

theorem labelWeight_ne [DecidableEq K] (I : Finset K) (i : K) : labelWeight I i ≠ 0 := by
  unfold labelWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (Finset.mem_erase.mp hj).1.symm

def centre [DecidableEq K] (I J : Finset K) (i j : K) (x y : ℕ) : K :=
  (y:K)*labelWeight I i/((x:K)*labelWeight J j)

abbrev Index := ℕ × ℕ × ℕ

def indices (c : Col n) : Finset Index :=
  range (c.u+1) ×ˢ range (c.v+1) ×ˢ range (c.s+1)

def support (s : Finset ι) (c : ι → Col n) : Finset Index :=
  s.biUnion (fun a => indices (c a))

def bin {R : Type*} [CommSemiring R] (u r : ℕ) (i : R) : R :=
  (u.choose r : R)*i^(u-r)

def rowTerm {R : Type*} [CommSemiring R] (c : Col n) (i j z : R) (p : Index) : R :=
  bin c.u p.1 i * bin c.v p.2.1 j * bin c.s p.2.2 z

def basis {R : Type*} [CommSemiring R] (X Y Z : R) (p : Index) : R :=
  X^p.1 * Y^p.2.1 * Z^p.2.2

def taylor (s : Finset ι) (w : ι → K) (c : ι → Col n) (i j z : K) (p : Index) : K :=
  ∑ a ∈ s, w a * rowTerm (c a) i j z p

theorem translated {R : Type*} [CommSemiring R] (X i : R) (u : ℕ) :
    (i+X)^u = ∑ r ∈ range (u+1), bin u r i * X^r := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro r _
  unfold bin
  ring

theorem expandColumn {R : Type*} [CommSemiring R] (c : Col n)
    (X Y Z i j z : R) :
    mono c (i+X) (j+Y) (z+Z) =
      ∑ q ∈ indices c, rowTerm c i j z q * basis X Y Z q := by
  unfold mono
  simp only [indices,Finset.sum_product,rowTerm,basis]
  rw [translated X,translated Y,translated Z,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro s _
  ring

theorem rowTerm_zero_outside {R : Type*} [CommSemiring R] (c : Col n)
    (i j z : R) (p : Index) (hp : p ∉ indices c) : rowTerm c i j z p = 0 := by
  by_cases h₁ : p.1 ≤ c.u
  · by_cases h₂ : p.2.1 ≤ c.v
    · have h₃ : c.s < p.2.2 := by
        by_contra! h
        exact hp (by simp [indices,h₁,h₂,h])
      simp [rowTerm,bin,Nat.choose_eq_zero_of_lt h₃]
    · simp [rowTerm,bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge h₂)]
  · simp [rowTerm,bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge h₁)]

theorem expandColumn_on {R : Type*} [CommSemiring R] (c : Col n)
    (X Y Z i j z : R) (S : Finset Index) (h : indices c ⊆ S) :
    mono c (i+X) (j+Y) (z+Z) =
      ∑ q ∈ S, rowTerm c i j z q * basis X Y Z q := by
  rw [expandColumn]
  apply Finset.sum_subset h
  intro q _ hq
  rw [rowTerm_zero_outside c i j z q hq,zero_mul]

def shifted (s : Finset Index) (w : Index → K) (X Y Z : LS K) :=
  ∑ p ∈ s, seriesConstant (w p) * basis X Y Z p

/-- The row formula really evaluates the original supported polynomial
after the three shifts, in the actual Laurent coefficient field. -/
theorem collect (s : Finset ι) (w : ι → K) (c : ι → Col n) (i j z : K)
    (X Y Z : LS K) :
    eval s (fun a => seriesConstant (w a)) c
      (seriesConstant i+X) (seriesConstant j+Y) (seriesConstant z+Z) =
      shifted (support s c) (taylor s w c i j z) X Y Z := by
  unfold eval shifted taylor
  simp only [← constantAlg,map_sum,map_mul,sum_mul]
  rw [sum_comm (s := support s c)]
  apply sum_congr rfl
  intro a ha
  have hs : indices (c a) ⊆ support s c := fun p hp => mem_biUnion.mpr ⟨a,ha,hp⟩
  rw [expandColumn_on (c a) X Y Z _ _ _ _ hs,mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [rowTerm,bin,map_mul,map_pow,map_natCast,mul_assoc]

/-- All ordinary, uncompressed Taylor conditions at the actual centers.
A numerical checker may establish these by reflection/rank reduction,
but this is the mathematical conclusion that it must supply. -/
def TaylorOK [DecidableEq K] (I J : Finset K) (A B : ℕ)
    (s : Finset ι) (w : ι → K) (c : ι → Col n) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    ∀ p ∈ support s c, p.2.2+(A+p.1)*x+(B+p.2.1)*y < n →
      taylor s w c i j (centre I J i j x y) p = 0

/-- At a shared mark, the actual positive multiplicities are g*x,g*y.
The coprime-reduced conditions suffice even when g>1. -/
theorem sharedTaylorOrder (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (i j z : K) (A B g x y : ℕ) (hg : 0 < g)
    {X Y Z : LS K} (hx : jetOrder ((g:ℤ)*x) X) (hy : jetOrder ((g:ℤ)*y) Y)
    (hz : jetOrder 1 Z)
    (ht : ∀ p ∈ support s c, p.2.2+(A+p.1)*x+(B+p.2.1)*y < n →
      taylor s w c i j z p = 0) :
    jetOrder (n-A*(g:ℤ)*x-B*(g:ℤ)*y) (eval s (fun a => seriesConstant (w a)) c
      (seriesConstant i+X) (seriesConstant j+Y) (seriesConstant z+Z)) := by
  rw [collect]
  unfold shifted
  apply orderSum
  intro p hp
  by_cases he : p.2.2+(A+p.1)*x+(B+p.2.1)*y < n
  · rw [ht p hp he,← constantAlg,map_zero,zero_mul]
    exact jetOrder_zero _
  have hX : x ≤ g*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1 ≤ g by omega)
  have hY : y ≤ g*y := by simpa only [one_mul] using Nat.mul_le_mul_right y (show 1 ≤ g by omega)
  have hW : n ≤ p.2.2+(A+p.1)*(g*x)+(B+p.2.1)*(g*y) :=
    (le_of_not_gt he).trans (add_le_add
      (add_le_add_right (Nat.mul_le_mul_left (A+p.1) hX) p.2.2)
      (Nat.mul_le_mul_left (B+p.2.1) hY))
  have hW' : (n:ℤ) ≤ (p.2.2:ℤ)+(A+p.1)*((g:ℤ)*x)+(B+p.2.1)*((g:ℤ)*y) := by
    exact_mod_cast hW
  have h := jetOrder_mul (seriesConstant_order (taylor s w c i j z p))
    (jetOrder_mul (jetOrder_mul (polePowLeading X hx p.1).1 (polePowLeading Y hy p.2.1).1)
      (polePowLeading Z hz p.2.2).1)
  unfold basis
  apply lower h
  linarith

#print axioms clearEval
#print axioms collect
#print axioms sharedTaylorOrder
#print axioms TaylorOK
end
end Conjectures.Erdos.P931.GeneralFirstOrder

