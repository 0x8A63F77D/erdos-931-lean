module
public import Erdos931.Geometry.Late.StrictLateFourDoubleShift

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem strictLateFour_doubleShift_jet02 (e : ℕ) (he : 7≤e) (h a b x y z : K)
    (hb : x-b≠0) (p : Fin 14→K[X]) (u : Fin 4) (hu : u=0 ∨ u=2) :
    strictLateFourJet u x y z (strictLateFourDoubleShift e h a b p)=
      (x-b)^e*(strictLateFourJet u (x+h) y ((x-a)/(x-b)*z) p-
        strictLateFourJet u x y z p) := by
  have h1 : u≠1 := by rcases hu with rfl|rfl <;> decide
  have h3 : u≠3 := by rcases hu with rfl|rfl <;> decide
  simp only [strictLateFourJet,LinearMap.coe_mk,AddHom.coe_mk,h1,ite_false,
    strictLateFourDoubleShift,strictLateFour_shiftLayer_eval,mul_sub,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [strictLateFourJetWeight,h3,ite_false,Nat.sub_zero]
  have hs : strictLateFourS i≤e := by unfold strictLateFourS; have := i.isLt; omega
  have hh := strictLateFour_power_scale e (strictLateFourS i) hs (x-a) (x-b) z hb
  linear_combination
    ((p i).eval (x+h) * (if u=2 then (strictLateFourV i:K) else 1) *
      y^(strictLateFourV i-if u=2 then 1 else 0)) * hh

theorem strictLateFour_doubleShift_jetZ (e : ℕ) (he : 7≤e) (h a b x y z : K)
    (hb : x-b≠0) (p : Fin 14→K[X]) :
    strictLateFourJet 3 x y z (strictLateFourDoubleShift e h a b p)=
      ((x-b)^e*((x-a)/(x-b)))*strictLateFourJet 3 (x+h) y ((x-a)/(x-b)*z) p-
        (x-b)^e*strictLateFourJet 3 x y z p := by
  simp only [strictLateFourJet,LinearMap.coe_mk,AddHom.coe_mk,show (3:Fin 4)≠1 by decide,ite_false,
    strictLateFourDoubleShift,strictLateFour_shiftLayer_eval,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [strictLateFourJetWeight,show (3:Fin 4)≠2 by decide,ite_false,ite_true,Nat.sub_zero]
  have hs : strictLateFourS i≤e := by unfold strictLateFourS; have := i.isLt; omega
  have hh := strictLateFour_Zscale e (strictLateFourS i) hs (x-a) (x-b) z hb
  linear_combination ((p i).eval (x+h)*y^strictLateFourV i)*hh

theorem strictLateFour_doubleShift_jetX (e : ℕ) (he : 7≤e) (h a b x y z : K)
    (hb : x-b≠0) (p : Fin 14→K[X]) :
    strictLateFourJet 1 x y z (strictLateFourDoubleShift e h a b p)=
      (x-b)^e*(strictLateFourJet 1 (x+h) y ((x-a)/(x-b)*z) p-
        strictLateFourJet 1 x y z p) +
      (e:K)*(x-b)^(e-1)*(strictLateFourJet 0 (x+h) y ((x-a)/(x-b)*z) p-
        strictLateFourJet 0 x y z p) +
      ((x-b)^(e-2)*((x-b)-(x-a))*z)*
        strictLateFourJet 3 (x+h) y ((x-a)/(x-b)*z) p := by
  simp only [strictLateFourJet,LinearMap.coe_mk,AddHom.coe_mk,ite_true,
    show (0:Fin 4)≠1 by decide,show (3:Fin 4)≠1 by decide,ite_false,
    strictLateFourDoubleShift,strictLateFour_shiftLayer_deriv_eval,mul_sub,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [strictLateFourJetWeight,show (1:Fin 4)≠2 by decide,
    show (1:Fin 4)≠3 by decide,show (0:Fin 4)≠2 by decide,
    show (0:Fin 4)≠3 by decide,show (3:Fin 4)≠2 by decide,
    ite_false,ite_true,Nat.sub_zero,one_mul]
  have hs : strictLateFourS i<e := by unfold strictLateFourS; have := i.isLt; omega
  have hh := strictLateFour_power_scale e (strictLateFourS i) hs.le (x-a) (x-b) z hb
  have h2 := strictLateFour_Xscale e (strictLateFourS i) hs (x-a) (x-b) z hb
  linear_combination ((p i).derivative.eval (x+h)*y^strictLateFourV i)*hh +
    ((p i).eval (x+h)*y^strictLateFourV i)*h2

-- At the missing endpoint the cleared layer and its derivative are zero;
-- the only exceptional exponent (e=7,s=6) is compensated by the top
-- coefficient's vanishing at b+h.
theorem strictLateFour_doubleShift_endpoint (e : ℕ) (he : 7≤e) (h a b y z : K)
    (p : Fin 14→K[X])
    (hp : ∀ i : Fin 14,e-strictLateFourS i=1→(p i).eval (b+h)=0)
    (u : Fin 4) :
    strictLateFourJet u b y z (strictLateFourDoubleShift e h a b p)=0 := by
  simp only [strictLateFourJet,LinearMap.coe_mk,AddHom.coe_mk,strictLateFourDoubleShift]
  apply Finset.sum_eq_zero
  intro i _
  have hs : strictLateFourS i≤6 := by unfold strictLateFourS; have := i.isLt; omega
  have he' : e-strictLateFourS i≠0 := by omega
  have h8 : e-1≠0 := by omega
  have h0 : e≠0 := by omega
  by_cases hu : u=1
  · rw [ite_eq_left hu,strictLateFour_shiftLayer_deriv_eval]
    by_cases ht : e-strictLateFourS i=1
    · simp [ht,hp i ht,zero_pow h8,zero_pow h0]
    · have hn : e-strictLateFourS i-1≠0 := by omega
      simp [zero_pow he',zero_pow hn,zero_pow h8,zero_pow h0]
  · rw [ite_eq_right hu,strictLateFour_shiftLayer_eval]
    simp [zero_pow he',zero_pow h0]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFour_doubleShift_jet02
#print axioms Conjectures.Erdos.P931.strictLateFour_doubleShift_jetZ
#print axioms Conjectures.Erdos.P931.strictLateFour_doubleShift_jetX
#print axioms Conjectures.Erdos.P931.strictLateFour_doubleShift_endpoint
