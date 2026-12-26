module
public import Erdos931.Geometry.Late.StrictLateFourFactorDegree

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem strictFactorReflect_constant (c : RatFunc K) :
    strictFactorReflect (C (C c))=C (C c) := by
  ext s v
  rw [strictFactorReflect_coeff]
  by_cases hs : s=0 <;> by_cases hv : v=0 <;> simp [hs,hv,coeff_C]

theorem strictReflectedFactor_nonzero {C : StrictFactorRing K} (hc : C≠0) :
    strictReflectedFactor C≠0 := by
  classical
  unfold strictReflectedFactor
  split
  · exact hc
  · exact mul_ne_zero hc ((map_ne_zero_iff _ (strictFactorReflectEquiv (K:=K)).injective).mpr hc)

/-- The reflection closure of an irreducible factor has a definite
parity, expressed by its reflection eigenvalue. -/
theorem strictReflectedFactor_parity (P : StrictFactorRing K) (hP : P≠0) :
    ∃ ε : RatFunc K,(ε=1∨ε= -1) ∧
      strictFactorReflect (strictReflectedFactor P)=C (C ε)*strictReflectedFactor P := by
  classical
  unfold strictReflectedFactor
  split
  · rename_i ha
    obtain ⟨u,hu⟩ := ha.symm
    obtain ⟨b,hbu,hb⟩ := Polynomial.isUnit_iff.mp u.isUnit
    obtain ⟨c,hcu,hc⟩ := Polynomial.isUnit_iff.mp hbu
    rw [←hb,←hc] at hu
    have he : strictFactorReflect P=C (C c)*P := by rw [←hu,mul_comm]
    have hh := congrArg (strictFactorReflect (K:=K)) he
    rw [strictFactorReflect_involutive,map_mul,strictFactorReflect_constant,he,←mul_assoc,←C_mul,←C_mul] at hh
    have hc2 : c*c=1 := by
      have h := mul_right_cancel₀ hP (show C (C (1:RatFunc K))*P=C (C (c*c))*P by simpa using hh)
      exact (C_injective.comp C_injective) h.symm
    have hz : (c-1)*(c+1)=0 := by linear_combination hc2
    have hs : c=1∨c= -1 := by
      rcases mul_eq_zero.mp hz with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    exact ⟨c,hs,he⟩
  · exact ⟨1,Or.inl rfl,by rw [map_mul,strictFactorReflect_involutive,C_1,C_1,one_mul,mul_comm]⟩

/-- A quotient of any actual reflection-fixed row by a reflected
factor has the same definite parity as that factor. -/
theorem strictReflectedFactor_quotient_parity (B P Q : StrictFactorRing K)
    (hB : B≠0) (hP : strictFactorReflect P=P) (hBQ : P=B*Q)
    (ε : RatFunc K) (hε : ε=1∨ε= -1) (he : strictFactorReflect B=C (C ε)*B) :
    strictFactorReflect Q=C (C ε)*Q := by
  have hh := congrArg (strictFactorReflect (K:=K)) hBQ
  rw [map_mul,hP,hBQ,he] at hh
  have h2 : ε*ε=1 := by rcases hε with h|h <;> simp [h]
  have hx : B*(C (C ε)*strictFactorReflect Q)=B*Q := by
    linear_combination -hh
  have hq := mul_left_cancel₀ hB hx
  calc
    strictFactorReflect Q=C (C (ε*ε))*strictFactorReflect Q := by rw [h2,C_1,C_1,one_mul]
    _ = C (C ε)*(C (C ε)*strictFactorReflect Q) := by rw [C_mul,C_mul,mul_assoc]
    _ = _ := by rw [hq]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactorReflect_constant
#print axioms Conjectures.Erdos.P931.strictReflectedFactor_nonzero
#print axioms Conjectures.Erdos.P931.strictReflectedFactor_parity
#print axioms Conjectures.Erdos.P931.strictReflectedFactor_quotient_parity
