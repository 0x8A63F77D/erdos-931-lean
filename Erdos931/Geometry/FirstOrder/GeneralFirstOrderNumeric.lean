module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderBaseChange
public import Erdos931.FiveThree.FiveThreeRank

@[expose] public section

/-!
# Exact finite row semantics for the general first-order criterion

A certificate may use any integer matrix, provided each actual full
low Taylor row (including its top-column entry) is exactly a checked
sparse rational linear combination of the supplied rows. This includes
reflection or coefficient replacement without identifying them by name.
A modular inverse is used solely to certify exact rational solvability.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Polynomial
open Finset
noncomputable section

structure Need where
  i : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  r : ℕ
  d : ℕ
  t : ℕ
  deriving DecidableEq, Repr

/-- Every actual positive coprime low-weight requirement is in this
finite list. The variable inner bounds avoid a large Cartesian cube. -/
def needs (k l n A B : ℕ) : List Need :=
  (List.range (n+1)).flatMap fun x =>
  (List.range (n+1)).flatMap fun y =>
  if 0 < x ∧ 0 < y ∧ x.Coprime y then
    (List.range (n-A*x-B*y)).flatMap fun r =>
    (List.range (n-(A+r)*x-B*y)).flatMap fun d =>
    (List.range (n-(A+r)*x-(B+d)*y)).flatMap fun t =>
    (List.range k).flatMap fun i =>
    (List.range l).map fun j => ⟨i,j,x,y,r,d,t⟩
  else []

theorem need_mem (k l n A B : ℕ) (hA : 0 < A) (hB : 0 < B) (a : Need)
    (hi : a.i < k) (hj : a.j < l)
    (hx : 0 < a.x) (hy : 0 < a.y) (hc : a.x.Coprime a.y)
    (hw : a.t+(A+a.r)*a.x+(B+a.d)*a.y < n) :
    a ∈ needs k l n A B := by
  have hax : a.x ≤ A*a.x := by
    simpa only [one_mul] using Nat.mul_le_mul_right a.x (show 1 ≤ A by omega)
  have hby : a.y ≤ B*a.y := by
    simpa only [one_mul] using Nat.mul_le_mul_right a.y (show 1 ≤ B by omega)
  have hrx : a.r ≤ a.r*a.x := by
    simpa only [mul_one] using Nat.mul_le_mul_left a.r (show 1 ≤ a.x by omega)
  have hdy : a.d ≤ a.d*a.y := by
    simpa only [mul_one] using Nat.mul_le_mul_left a.d (show 1 ≤ a.y by omega)
  have h := hw
  simp only [Nat.add_mul] at h
  unfold needs
  refine List.mem_flatMap.mpr ⟨a.x,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.y,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left ⟨hx,hy,hc⟩]
  refine List.mem_flatMap.mpr ⟨a.r,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.d,List.mem_range.mpr (by simp only [Nat.add_mul]; omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.t,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a.i,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨a.j,List.mem_range.mpr hj,by cases a; rfl⟩

def labelZ (k i : ℕ) : ℤ := 2*(i:ℤ)+1-(k:ℤ)
def labelQ (k i : ℕ) : ℚ := 2*(i:ℚ)+1-(k:ℚ)

theorem labelCast (k i : ℕ) : (labelZ k i : ℚ) = labelQ k i := by
  simp only [labelZ,labelQ,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]

def needCentre (k l : ℕ) (a : Need) : ℚ :=
  centre (centeredLabels k) (centeredLabels l) (labelQ k a.i) (labelQ l a.j) a.x a.y

def rawIndex (a : Need) : Index := (a.r,a.d,a.t)

/-- Computable integer row in the original monomial basis. The
denominator is the exact denominator of the actual rational centre. -/
def intEntry (k l : ℕ) {n : ℕ} (a : Need) (m : Col n) : ℤ :=
  let z := needCentre k l a
  if a.t ≤ m.s then
    bin m.u a.r (labelZ k a.i) * bin m.v a.d (labelZ l a.j) *
      (m.s.choose a.t : ℤ) * z.num^(m.s-a.t) * (z.den:ℤ)^(n-m.s)
  else 0

theorem intEntry_sound (k l : ℕ) {n : ℕ} (a : Need) (m : Col n) :
    (intEntry k l a m : ℚ) = ((needCentre k l a).den : ℚ)^(n-a.t) *
      rowTerm m (labelQ k a.i) (labelQ l a.j) (needCentre k l a) (rawIndex a) := by
  let z := needCentre k l a
  have hq : (z.den:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt z.den_pos)
  by_cases ht : a.t ≤ m.s
  · have hs : (z.den:ℚ)^(n-a.t) = (z.den:ℚ)^(m.s-a.t)*(z.den:ℚ)^(n-m.s) := by
      rw [← pow_add,show m.s-a.t+(n-m.s)=n-a.t by have := m.bound; omega]
    have hp : z^(m.s-a.t) = (z.num:ℚ)^(m.s-a.t)/(z.den:ℚ)^(m.s-a.t) := by
      calc
        _ = (((z.num:ℚ)/(z.den:ℚ))^(m.s-a.t)) :=
          congrArg (fun v : ℚ => v^(m.s-a.t)) (Rat.num_div_den z).symm
        _ = _ := div_pow _ _ _
    change ((if a.t ≤ m.s then
        bin m.u a.r (labelZ k a.i) * bin m.v a.d (labelZ l a.j) *
          (m.s.choose a.t:ℤ) * z.num^(m.s-a.t) * (z.den:ℤ)^(n-m.s) else 0 : ℤ):ℚ)
      = (z.den:ℚ)^(n-a.t)*rowTerm m (labelQ k a.i) (labelQ l a.j) z (rawIndex a)
    rw [ite_eq_left ht]
    simp only [rowTerm,rawIndex,bin,Int.cast_mul,Int.cast_pow,Int.cast_natCast,labelCast,hs,hp]
    field_simp [pow_ne_zero (m.s-a.t) hq]
  · simp [intEntry,ht,rowTerm,rawIndex,bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]

variable {n N R : ℕ}

def rowSum (k l : ℕ) (a : Need) (w : Fin N → ℚ) (cols : Fin N → Col n) (top : Col n) : ℚ :=
  (∑ j : Fin N, (intEntry k l a (cols j):ℚ)*w j)+(intEntry k l a top:ℚ)

theorem rowSum_scaled (k l : ℕ) (a : Need) (w : Fin N → ℚ) (cols : Fin N → Col n) (top : Col n) :
    rowSum k l a w cols top = ((needCentre k l a).den : ℚ)^(n-a.t) *
      taylor (withTop univ) (plus 1 w) (plus top cols)
        (labelQ k a.i) (labelQ l a.j) (needCentre k l a) (rawIndex a) := by
  unfold rowSum taylor
  rw [withTopSum]
  simp only [plus,one_mul,intEntry_sound]
  rw [mul_add,Finset.mul_sum,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem TaylorOK_of_fullRows (k l A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (w : Fin N → ℚ) (cols : Fin N → Col n) (top : Col n)
    (h : ∀ a ∈ needs k l n A B, rowSum k l a w cols top = 0) :
    TaylorOK (centeredLabels k) (centeredLabels l) A B (withTop univ) (plus 1 w) (plus top cols) := by
  intro i hi j hj x y hx hy hc p _ hw
  obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hj
  let a : Need := ⟨i',j',x,y,p.1,p.2.1,p.2.2⟩
  have ha : a ∈ needs k l n A B := need_mem k l n A B hA hB a
    (Finset.mem_range.mp hi') (Finset.mem_range.mp hj') hx hy hc hw
  have e := h a ha
  rw [rowSum_scaled] at e
  have hq : ((needCentre k l a).den:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (needCentre k l a).den_pos)
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hq)

/-- Sparse exact rational combination, valid for ordinary reflected
rows, coefficient replacement, or other proved/computed row relations. -/
def combine (a : List (Fin R × ℚ)) (v : Fin R → ℚ) : ℚ :=
  (a.map (fun t => t.2*v t.1)).sum

theorem combine_solution (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ) (w : Fin N → ℚ)
    (h : ∀ i, (∑ j : Fin N, (U i j:ℚ)*w j)+(v i:ℚ)=0)
    (a : List (Fin R × ℚ)) :
    (∑ j : Fin N, combine a (fun i => (U i j:ℚ))*w j)+combine a (fun i => (v i:ℚ))=0 := by
  induction a with
  | nil => simp [combine]
  | cons t ts ih =>
    simp only [combine,List.map_cons,List.sum_cons]
    simp only [add_mul]
    rw [Finset.sum_add_distrib]
    calc
      _ = t.2*((∑ j : Fin N, (U t.1 j:ℚ)*w j)+(v t.1:ℚ))+
        ((∑ j : Fin N, combine ts (fun i => (U i j:ℚ))*w j)+combine ts (fun i => (v i:ℚ))) := by
        rw [mul_add,Finset.mul_sum]
        simp only [combine,mul_assoc]
        ring
      _ = _ := by rw [h,ih,mul_zero,add_zero]

/-- The supplied *augmented* integer matrix must span all actual low
Taylor rows. This test checks the top entry as well as every lower
entry. Combinations are supplied by the generator but verified exactly. -/
def coverCheck (k l A B : ℕ) (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (comb : Need → List (Fin R × ℚ)) : Bool :=
  (needs k l n A B).all fun a => decide
    ((intEntry k l a top:ℚ)=combine (comb a) (fun i => (v i:ℚ)) ∧
      ∀ j : Fin N, (intEntry k l a (cols j):ℚ)=combine (comb a) (fun i => (U i j:ℚ)))

theorem TaylorOK_of_cover (k l A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (cols : Fin N → Col n) (top : Col n) (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (comb : Need → List (Fin R × ℚ)) (hcover : coverCheck k l A B cols top U v comb = true)
    (w : Fin N → ℚ) (h : ∀ i, (∑ j : Fin N, (U i j:ℚ)*w j)+(v i:ℚ)=0) :
    TaylorOK (centeredLabels k) (centeredLabels l) A B (withTop univ) (plus 1 w) (plus top cols) := by
  apply TaylorOK_of_fullRows k l A B hA hB
  intro a ha
  obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp hcover a ha)
  unfold rowSum
  simp_rw [h1,h2]
  exact combine_solution U v w h (comb a)

theorem witness_of_modInv {p : ℕ} (hp : 1 < p)
    (k l A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (cols : Fin N → Col n) (top : Col n) (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (comb : Need → List (Fin R × ℚ)) (hcover : coverCheck k l A B cols top U v comb = true)
    (chosen : Fin R → Fin N) (hinj : Function.Injective chosen)
    (inv : Matrix (Fin R) (Fin R) (ZMod p))
    (hinv : inv*(U.submatrix id chosen).map (Int.castRingHom (ZMod p))=1) :
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels k) (centeredLabels l) A B
      (withTop univ) (plus 1 w) (plus top cols) := by
  obtain ⟨w,hw⟩ := exists_rat_sol_of_mod_inv hp U v chosen hinj inv hinv
  exact ⟨w,TaylorOK_of_cover k l A B hA hB cols top U v comb hcover w hw⟩

#print axioms need_mem
#print axioms intEntry_sound
#print axioms rowSum_scaled
#print axioms TaylorOK_of_fullRows
#print axioms combine_solution
#print axioms TaylorOK_of_cover
#print axioms witness_of_modInv
end
end Conjectures.Erdos.P931.GeneralFirstOrder

