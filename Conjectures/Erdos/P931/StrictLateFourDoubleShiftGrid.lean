module
public import Conjectures.Erdos.P931.StrictLateFourDoubleShiftJets

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem strictLateFourPositive_mem (i : Fin 2) :
    strictLateFourPositive (K:=K) i∈strictAPLabels 4 := by
  fin_cases i
  · apply Finset.mem_image.mpr
    exact ⟨2,by decide,by norm_num [strictAPLabel,strictLateFourPositive]⟩
  · apply Finset.mem_image.mpr
    exact ⟨3,by decide,by norm_num [strictAPLabel,strictLateFourPositive]⟩

theorem strictLateFour_doubleShift_grid (k e : ℕ) (he : 7≤e) (h a b : K)
    (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
    (hrow : ∀ x∈strictAPLabels k,x=b ∨ x+h∈strictAPLabels k)
    (d : Fin 14→ℕ) (p : strictLateFourDoubleSpace (K:=K) k d)
    (hp : ∀ i : Fin 14,e-strictLateFourS i=1→(p.val i).eval (b+h)=0) :
    strictLateFourDoubleShift e h a b p.val∈LinearMap.ker (strictLateFourGridMap k) := by
  change strictLateFourGridMap k _=0
  funext v
  rcases v with ⟨⟨x,hx⟩,i,u⟩
  let y : K := strictLateFourPositive i
  let z : K := strictAPResidue k 4 x y
  change strictLateFourJet u x y z (strictLateFourDoubleShift e h a b p.val)=0
  by_cases hb : x=b
  · subst x
    exact strictLateFour_doubleShift_endpoint e he h a b y z p.val hp u
  · have hx' := (hrow x hx).resolve_left hb
    have hb' := sub_ne_zero.mpr hb
    have hy : y∈strictAPLabels 4 := strictLateFourPositive_mem i
    have hr : strictAPResidue k 4 (x+h) y=(x-a)/(x-b)*z := by
      have H := strictAP_derivative_transport (strictAPRootPoly k) x h a b hH
        (strictAPRootPoly_eval k x hx) (strictAPRootPoly_eval k _ hx') hb'
      unfold z strictAPResidue
      rw [H,mul_div_assoc]
    have hv (v : Fin 4) : strictLateFourJet v x y z p.val=0 :=
      strictLateFourDoubleSpace_fullGrid k d p x y hx hy v
    have hv' (v : Fin 4) : strictLateFourJet v (x+h) y ((x-a)/(x-b)*z) p.val=0 := by
      rw [←hr]
      exact strictLateFourDoubleSpace_fullGrid k d p (x+h) y hx' hy v
    fin_cases u
    · change strictLateFourJet 0 x y z (strictLateFourDoubleShift e h a b p.val)=0
      rw [strictLateFour_doubleShift_jet02 e he h a b x y z hb' p.val 0 (Or.inl rfl),
        hv',hv]
      simp
    · change strictLateFourJet 1 x y z (strictLateFourDoubleShift e h a b p.val)=0
      rw [strictLateFour_doubleShift_jetX e he h a b x y z hb' p.val]
      simp [hv',hv]
    · change strictLateFourJet 2 x y z (strictLateFourDoubleShift e h a b p.val)=0
      rw [strictLateFour_doubleShift_jet02 e he h a b x y z hb' p.val 2 (Or.inr rfl),
        hv',hv]
      simp
    · change strictLateFourJet 3 x y z (strictLateFourDoubleShift e h a b p.val)=0
      rw [strictLateFour_doubleShift_jetZ e he h a b x y z hb' p.val,hv',hv]
      simp

theorem strictLateFour_Nshift_pos (k M D j : ℕ) (p : strictLateFourN (K:=K) k M D (j+7)) :
    strictLateFourDoubleShift 8 2 (-(k:K)-1) ((k:K)-1) p.val∈
      strictLateFourN (K:=K) k M D j := by
  refine ⟨strictLateFour_shift_cap 8 j k M D (by decide) _ _ _ _ p.property.1,?_⟩
  apply strictLateFour_doubleShift_grid k 8 (by decide) _ _ _ (strictAPRootPoly_shift_pos k)
    (strictAP_neighbor_pos k) _ p
  intro i hi
  unfold strictLateFourS at hi
  have hd := i.isLt
  omega

theorem strictLateFour_Nshift_neg (k M D j : ℕ) (p : strictLateFourN (K:=K) k M D (j+7)) :
    strictLateFourDoubleShift 8 (-2) ((k:K)+1) (1-(k:K)) p.val∈
      strictLateFourN (K:=K) k M D j := by
  refine ⟨strictLateFour_shift_cap 8 j k M D (by decide) _ _ _ _ p.property.1,?_⟩
  apply strictLateFour_doubleShift_grid k 8 (by decide) _ _ _ (strictAPRootPoly_shift_neg k)
    (strictAP_neighbor_neg k) _ p
  intro i hi
  unfold strictLateFourS at hi
  have hd := i.isLt
  omega

omit [CharZero K] in
theorem strictLateFour_Uendpoint (k M D j : ℕ) (p : strictLateFourU (K:=K) k M D j)
    (i : Fin 14) (hi : 7-strictLateFourS i=1) :
    (p.val i).eval ((k:K)+1)=0 ∧ (p.val i).eval (-((k:K)+1))=0 := by
  have h12 : (12:ℕ) ≤ i.val := by unfold strictLateFourS at hi; have := i.isLt; omega
  let t : Fin 2 := ⟨i.val-12,by have := i.isLt; omega⟩
  have ht : (⟨12+t.val,by have := t.isLt; omega⟩ : Fin 14)=i := by
    apply Fin.ext
    change 12+(i.val-12)=i.val
    omega
  have h1 := congrFun p.property.2.2 (t,(0:Fin 2))
  have h2 := congrFun p.property.2.2 (t,(1:Fin 2))
  change (p.val ⟨12+t.val,by have := t.isLt; omega⟩).eval ((k:K)+1)=0 at h1
  change (p.val ⟨12+t.val,by have := t.isLt; omega⟩).eval (-((k:K)+1))=0 at h2
  rw [ht] at h1 h2
  exact ⟨h1,h2⟩

theorem strictLateFour_Ushift_pos (k M D j : ℕ) (p : strictLateFourU (K:=K) k M D (j+6)) :
    strictLateFourDoubleShift 7 2 (-(k:K)-1) ((k:K)-1) p.val∈
      strictLateFourN (K:=K) k M D j := by
  refine ⟨strictLateFour_shift_cap 7 j k M D (by decide) _ _ _ _ p.property.1,?_⟩
  let q : strictLateFourN (K:=K) k M D (j+6) := ⟨p.val,p.property.1,p.property.2.1⟩
  apply strictLateFour_doubleShift_grid k 7 (by decide) _ _ _ (strictAPRootPoly_shift_pos k)
    (strictAP_neighbor_pos k) _ q
  intro i hi
  change (p.val i).eval ((k:K)-1+2)=0
  rw [show (k:K)-1+2=(k:K)+1 by ring]
  exact (strictLateFour_Uendpoint k M D (j+6) p i hi).1

theorem strictLateFour_Ushift_neg (k M D j : ℕ) (p : strictLateFourU (K:=K) k M D (j+6)) :
    strictLateFourDoubleShift 7 (-2) ((k:K)+1) (1-(k:K)) p.val∈
      strictLateFourN (K:=K) k M D j := by
  refine ⟨strictLateFour_shift_cap 7 j k M D (by decide) _ _ _ _ p.property.1,?_⟩
  let q : strictLateFourN (K:=K) k M D (j+6) := ⟨p.val,p.property.1,p.property.2.1⟩
  apply strictLateFour_doubleShift_grid k 7 (by decide) _ _ _ (strictAPRootPoly_shift_neg k)
    (strictAP_neighbor_neg k) _ q
  intro i hi
  change (p.val i).eval (1-(k:K)+(-2))=0
  rw [show (1:K)-(k:K)+(-2)=-((k:K)+1) by ring]
  exact (strictLateFour_Uendpoint k M D (j+6) p i hi).2

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourPositive_mem
#print axioms Conjectures.Erdos.P931.strictLateFour_doubleShift_grid
#print axioms Conjectures.Erdos.P931.strictLateFour_Nshift_pos
#print axioms Conjectures.Erdos.P931.strictLateFour_Nshift_neg
#print axioms Conjectures.Erdos.P931.strictLateFour_Uendpoint
#print axioms Conjectures.Erdos.P931.strictLateFour_Ushift_pos
#print axioms Conjectures.Erdos.P931.strictLateFour_Ushift_neg
