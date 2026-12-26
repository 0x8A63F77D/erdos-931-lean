module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderRadix
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumeric
public import Erdos931.FiveThree.Case1.FiveThreeCase1Bridge

@[expose] public section

/-!
# Exact integer solutions on the original label grids

A signed radix sum verifies all label pairs for a fixed Taylor index and
ray. The formula uses the unreduced numerator and denominator of the
actual centre, so the two axes separate. Every coefficient is an integer
and the leading coefficient must be nonzero.
-/

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix
open Finset
noncomputable section

structure Site where
  label : ℤ
  deriv : ℤ

structure Axis where
  pts : List Site
  labelMax : ℕ
  derivMax : ℕ

def bounded (I : Axis) : Bool :=
  I.pts.all fun p => decide (p.label.natAbs ≤ I.labelMax ∧ p.deriv.natAbs ≤ I.derivMax)

def covered (k : ℕ) (I : Axis) : Bool :=
  (List.range k).all fun u => I.pts.any fun p =>
    decide (p.label = labelZ k u ∧
      (p.deriv:ℚ) = labelWeight (centeredLabels k) (labelQ k u))

theorem site_mem (k : ℕ) (I : Axis) (h : covered k I = true)
    (i : ℚ) (hi : i ∈ centeredLabels k) :
    ∃ p ∈ I.pts, (p.label:ℚ) = i ∧
      (p.deriv:ℚ) = labelWeight (centeredLabels k) i := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  have ha := List.all_eq_true.mp h u (List.mem_range.mpr (Finset.mem_range.mp hu))
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp ha
  obtain ⟨hx,hd⟩ := of_decide_eq_true he
  exact ⟨p,hp,by rw [hx,labelCast]; rfl, hd⟩

structure Ray where
  x : ℕ
  y : ℕ
  r : ℕ
  d : ℕ
  t : ℕ

def rays (n A B : ℕ) : List Ray :=
  (List.range (n+1)).flatMap fun x =>
  (List.range (n+1)).flatMap fun y =>
  if 0 < x ∧ 0 < y ∧ x.Coprime y then
    (List.range (n-A*x-B*y)).flatMap fun r =>
    (List.range (n-(A+r)*x-B*y)).flatMap fun d =>
    (List.range (n-(A+r)*x-(B+d)*y)).map fun t => ⟨x,y,r,d,t⟩
  else []

theorem mem_rays (n A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (p : Index) (hw : p.2.2+(A+p.1)*x+(B+p.2.1)*y < n) :
    (⟨x,y,p.1,p.2.1,p.2.2⟩ : Ray) ∈ rays n A B := by
  have hax : x ≤ A*x := by
    simpa only [one_mul] using Nat.mul_le_mul_right x (show 1 ≤ A by omega)
  have hby : y ≤ B*y := by
    simpa only [one_mul] using Nat.mul_le_mul_right y (show 1 ≤ B by omega)
  have hrx : p.1 ≤ p.1*x := by
    simpa only [mul_one] using Nat.mul_le_mul_left p.1 (show 1 ≤ x by omega)
  have hdy : p.2.1 ≤ p.2.1*y := by
    simpa only [mul_one] using Nat.mul_le_mul_left p.2.1 (show 1 ≤ y by omega)
  simp only [Nat.add_mul] at hw
  unfold rays
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left ⟨hx,hy,hc⟩]
  refine List.mem_flatMap.mpr ⟨p.1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨p.2.1,List.mem_range.mpr (by simp only [Nat.add_mul]; omega),?_⟩
  exact List.mem_map.mpr ⟨p.2.2,List.mem_range.mpr (by simp only [Nat.add_mul]; omega),rfl⟩

structure Term (n : ℕ) where
  col : Col n
  coeff : ℤ

variable {n : ℕ}

def scalar (a : Ray) (c : Term n) : ℤ :=
  c.coeff * ((fastChoose c.col.u a.r * fastChoose c.col.v a.d *
    fastChoose c.col.s a.t * a.y^(c.col.s-a.t) * a.x^(n-c.col.s) : ℕ):ℤ)

def moment (u v : ℕ) (p : Site) : ℤ := p.label^u * p.deriv^v

def left (a : Ray) (c : Term n) : Site → ℤ := moment (c.col.u-a.r) (c.col.s-a.t)
def right (a : Ray) (c : Term n) : Site → ℤ := moment (c.col.v-a.d) (n-c.col.s)

def upper (I J : Axis) (a : Ray) : List (Term n) → ℕ
  | [] => 0
  | c :: cs => (scalar a c).natAbs *
      (I.labelMax^(c.col.u-a.r) * I.derivMax^(c.col.s-a.t)) *
      (J.labelMax^(c.col.v-a.d) * J.derivMax^(n-c.col.s)) + upper I J a cs

theorem moment_le (I : Axis) (hI : bounded I = true) (u v : ℕ)
    (p : Site) (hp : p ∈ I.pts) :
    (moment u v p).natAbs ≤ I.labelMax^u * I.derivMax^v := by
  obtain ⟨hx,hd⟩ := of_decide_eq_true (List.all_eq_true.mp hI _ hp)
  rw [moment,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hd _)

theorem cell_le (I J : Axis) (hI : bounded I = true) (hJ : bounded J = true)
    (a : Ray) (cs : List (Term n)) (p : Site) (hp : p ∈ I.pts) (q : Site) (hq : q ∈ J.pts) :
    (cell (scalar a) (left a) (right a) p q cs).natAbs ≤ upper I J a cs := by
  induction cs with
  | nil => simp [cell, upper]
  | cons c cs ih =>
    rw [cell,upper]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (moment_le I hI _ _ p hp))
      (moment_le J hJ _ _ q hq)

def check (I J : Axis) (B : ℕ) (cs : List (Term n)) (a : Ray) : Bool :=
  decide (upper I J a cs < B) &&
    (tensor B I.pts J.pts (scalar a) (left a) (right a) cs == 0)

theorem check_sound (I J : Axis) (hI : bounded I = true) (hJ : bounded J = true)
    (a : Ray) (B : ℕ) (cs : List (Term n)) (h : check I J B cs a = true) :
    ∀ p ∈ I.pts, ∀ q ∈ J.pts, cell (scalar a) (left a) (right a) p q cs = 0 := by
  obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp h
  have hlt := of_decide_eq_true hb
  exact tensor_zero B (Nat.zero_lt_of_lt hlt) I.pts J.pts _ _ _ _
    (fun p hp q hq => (cell_le I J hI hJ a cs p hp q hq).trans_lt hlt)
    (eq_of_beq ht)

/-- Clear the denominator without reducing the centre first. -/
theorem one_term (a : Ray) (c : Term n) (p q : Site)
    (hq : (a.x:ℚ) * q.deriv ≠ 0) :
    ((scalar a c * left a c p * right a c q : ℤ):ℚ) =
    ((a.x:ℚ) * q.deriv)^(n-a.t) *
      ((c.coeff:ℚ) * rowTerm c.col (p.label:ℚ) q.label
        ((a.y:ℚ) * p.deriv / ((a.x:ℚ) * q.deriv)) (a.r,a.d,a.t)) := by
  by_cases ht : a.t ≤ c.col.s
  · have hz : ∀ u : ℚ, ((a.x:ℚ) * q.deriv)^(n-a.t) *
        (u / ((a.x:ℚ) * q.deriv))^(c.col.s-a.t) =
          u^(c.col.s-a.t) * ((a.x:ℚ) * q.deriv)^(n-c.col.s) := by
      intro u
      rw [show n-a.t = c.col.s-a.t + (n-c.col.s) by have := c.col.bound; omega,
        pow_add, div_pow]
      field_simp
    unfold scalar left right moment rowTerm bin
    simp only [fastChoose_eq_choose,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      Nat.cast_mul,Nat.cast_pow]
    conv_rhs =>
      arg 2
      rw [← mul_assoc, ← mul_assoc]
    conv_rhs => rw [mul_left_comm, hz]
    simp only [mul_pow]
    ring
  · simp [scalar,fastChoose_eq_choose,rowTerm,bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.check_sound
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.one_term
