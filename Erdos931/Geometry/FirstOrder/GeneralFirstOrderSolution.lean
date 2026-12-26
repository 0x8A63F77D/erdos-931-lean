module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderExact
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumericWeights

@[expose] public section

/-! # Rational Taylor witnesses from the full signed integer grid checks -/

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix
open Finset
noncomputable section
variable {n : ℕ}

theorem cell_sum (a : Ray) (p q : Site) (cs : List (Term n)) :
    cell (scalar a) (left a) (right a) p q cs =
      ∑ i : Fin cs.length,
        scalar a (cs.get i) * left a (cs.get i) p * right a (cs.get i) q := by
  let f := fun c : Term n => scalar a c * left a c p * right a c q
  have e : cell (scalar a) (left a) (right a) p q cs = (cs.map f).sum := by
    induction cs with
    | nil => simp [cell]
    | cons c cs ih => simp only [cell,List.map_cons,List.sum_cons,ih,f]
  rw [e, ← Fin.sum_ofFn]
  have h := congrArg (fun xs => (List.map f xs).sum) (List.ofFn_getElem (xs := cs))
  simp only [List.map_ofFn] at h
  exact h.symm

def cols (cs : List (Term n)) (i : Fin cs.length) : Col n := (cs.get i).col
def sol (top : Term n) (cs : List (Term n)) (i : Fin cs.length) : ℚ :=
  ((cs.get i).coeff:ℚ) / top.coeff

theorem taylor_of_cell (a : Ray) (p q : Site) (top : Term n) (cs : List (Term n))
    (htop : top.coeff ≠ 0) (hq : (a.x:ℚ) * q.deriv ≠ 0)
    (hz : cell (scalar a) (left a) (right a) p q (top :: cs) = 0) :
    taylor (withTop univ) (plus 1 (sol top cs)) (plus top.col (cols cs))
      (p.label:ℚ) q.label ((a.y:ℚ) * p.deriv / ((a.x:ℚ) * q.deriv)) (a.r,a.d,a.t) = 0 := by
  rw [cell,cell_sum] at hz
  have h : (((scalar a top * left a top p * right a top q +
      ∑ i : Fin cs.length, scalar a (cs.get i) * left a (cs.get i) p * right a (cs.get i) q : ℤ)):ℚ) = 0 :=
    by exact_mod_cast hz
  rw [Int.cast_add,Int.cast_sum,one_term a top p q hq] at h
  simp_rw [one_term a _ p q hq] at h
  rw [← Finset.mul_sum,← mul_add] at h
  have hraw := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hq)
  have hn : (top.coeff:ℚ) ≠ 0 := by exact_mod_cast htop
  apply (mul_eq_zero.mp (show (top.coeff:ℚ) *
      taylor (withTop univ) (plus 1 (sol top cs)) (plus top.col (cols cs))
        (p.label:ℚ) q.label ((a.y:ℚ) * p.deriv / ((a.x:ℚ) * q.deriv)) (a.r,a.d,a.t) = 0 from
    ?_)).resolve_left hn
  rw [taylor,withTopSum]
  simp only [plus,one_mul,sol,cols]
  rw [mul_add,Finset.mul_sum]
  simp_rw [← mul_assoc (top.coeff:ℚ) (_ / top.coeff : ℚ), mul_div_cancel₀ _ hn]
  exact hraw

theorem witness (k l A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (I J : Axis) (hI : bounded I = true) (hJ : bounded J = true)
    (hi : covered k I = true) (hj : covered l J = true)
    (top : Term n) (cs : List (Term n)) (htop : top.coeff ≠ 0) (base : ℕ)
    (h : (rays n A B).all (check I J base (top :: cs)) = true) :
    ∃ w : Fin cs.length → ℚ,
      TaylorOK (centeredLabels k) (centeredLabels l) A B
        (withTop univ) (plus 1 w) (plus top.col (cols cs)) := by
  refine ⟨sol top cs, ?_⟩
  intro i hki j hlj x y hx hy hc index _ hw
  obtain ⟨p,hp,hpi,hpd⟩ := site_mem k I hi i hki
  obtain ⟨q,hq,hqj,hqd⟩ := site_mem l J hj j hlj
  let a : Ray := ⟨x,y,index.1,index.2.1,index.2.2⟩
  have ha : a ∈ rays n A B := mem_rays n A B hA hB x y hx hy hc index hw
  have hz := check_sound I J hI hJ a base _ (List.all_eq_true.mp h a ha) p hp q hq
  have hden : (a.x:ℚ) * q.deriv ≠ 0 := by
    rw [hqd]
    exact mul_ne_zero (by change (x:ℚ) ≠ 0; exact_mod_cast hx.ne') (labelWeight_ne _ _)
  have he := taylor_of_cell a p q top cs htop hden hz
  rw [hpi,hqj,hpd,hqd] at he
  exact he

theorem all_append (f : Ray → Bool) (as bs : List Ray) (ha : as.all f = true)
    (hb : bs.all f = true) : (as ++ bs).all f = true := by
  rw [List.all_append,ha,hb]
  rfl

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.taylor_of_cell
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.witness
