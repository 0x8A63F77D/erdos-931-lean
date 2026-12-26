module
public import Erdos931.Geometry.Late.StrictLateFourFactorDegree

@[expose] public section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {E L : Type*} [Field E] [Field L]

theorem strictEven_resultant_not_coprime
    (φ : E[X]→+*L) (r : L) (m : ℕ)
    (hsmall : ∀ p : E[X],p≠0 → p.natDegree≤6*m → φ p≠0)
    (P Q : E[X][X]) (hP : P≠0) (hQ : Q≠0)
    (hp : P.natDegree≤3) (hq : Q.natDegree≤3)
    (hp' : ∀ i,(P.coeff i).natDegree≤m)
    (hq' : ∀ i,(Q.coeff i).natDegree≤m)
    (hzP : (P.map φ).eval r=0) (hzQ : (Q.map φ).eval r=0) :
    ¬ IsCoprime (P.map (algebraMap E[X] (RatFunc E)))
      (Q.map (algebraMap E[X] (RatFunc E))) := by
  intro hc
  let ψ := algebraMap E[X] (RatFunc E)
  have hi : Function.Injective ψ := RatFunc.algebraMap_injective E
  have hres := Polynomial.resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
    Polynomial.resultant_map_map] at hres
  have hn : P.resultant Q≠0 := by
    intro h
    exact hres (by simp [h])
  have hd := strictLateFour_resultant_degree P Q m hp' hq'
  have hmul := Nat.mul_le_mul_right m (show P.natDegree+Q.natDegree≤6 by omega)
  have hsep := hsmall _ hn (by omega : (P.resultant Q).natDegree≤6*m)
  have hmapP : (P.map φ).natDegree=P.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ (hsmall _ (leadingCoeff_ne_zero.mpr hP) (by rw [← coeff_natDegree]; exact (hp' _).trans (by omega)))
  have hmapQ : (Q.map φ).natDegree=Q.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ (hsmall _ (leadingCoeff_ne_zero.mpr hQ) (by rw [← coeff_natDegree]; exact (hq' _).trans (by omega)))
  have hnP : P.map φ≠0 := by
    intro h
    have h' := hsmall _ (leadingCoeff_ne_zero.mpr hP) (by rw [← coeff_natDegree]; exact (hp' _).trans (by omega) : P.leadingCoeff.natDegree≤6*m)
    rw [← coeff_natDegree,← coeff_map,h] at h'
    exact h' rfl
  have hnc : ¬ IsCoprime (P.map φ) (Q.map φ) := by
    rintro ⟨a,b,hab⟩
    have he := congrArg (eval r) hab
    simp [eval_add,eval_mul,hzP,hzQ] at he
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl hnP,hnc⟩
  rw [hmapP,hmapQ,Polynomial.resultant_map_map] at hz
  exact hsep hz


theorem strictEven_common_irreducible
    (φ : E[X]→+*L) (r : L) (m : ℕ)
    (hsmall : ∀ p : E[X],p≠0 → p.natDegree≤6*m → φ p≠0)
    (P : E[X][X]) (hP : P≠0) (hp : P.natDegree≤3)
    (hp' : ∀ i,(P.coeff i).natDegree≤m) (hzP : (P.map φ).eval r=0) :
    ∃ A : E[X][X],Irreducible A ∧ 0<A.natDegree ∧ A.natDegree≤3 ∧
      (∀ i,(A.coeff i).natDegree≤m) ∧ (A.map φ).eval r=0 ∧
      ∀ Q : E[X][X], Q.natDegree≤3 → (∀ i,(Q.coeff i).natDegree≤m) →
        (Q.map φ).eval r=0 → A∣Q := by
  let ev : E[X][X]→+*L := Polynomial.eval₂RingHom φ r
  obtain ⟨A,hA,hdiv,hz⟩ := strictLateFour_actual_irreducible ev P hP (by simpa [ev,eval_map] using hzP)
  have hAz : (A.map φ).eval r=0 := by simpa [ev,eval_map] using hz
  obtain ⟨hc,hd⟩ := strictLateFour_factor_bounds A P hP hdiv m 3 hp' hp
  have hpos : 0<A.natDegree := by
    by_contra! hn
    have he : A=C (A.coeff 0) := eq_C_of_natDegree_le_zero hn
    have hne : A.coeff 0≠0 := by intro h; exact hA.ne_zero (by rw [he,h,C_0])
    have h := hsmall _ hne ((hc 0).trans (by omega))
    exact h (by rw [he,map_C,eval_C] at hAz; exact hAz)
  have hprim : A.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro a ha
    obtain ⟨b,hb⟩ := ha
    rcases hA.isUnit_or_isUnit hb with hu|hu
    · exact isUnit_C.mp hu
    · have he := natDegree_mul (show C a≠0 from fun h => hA.ne_zero (hb.trans (by rw [h,zero_mul]))) hu.ne_zero
      rw [← hb,natDegree_C,natDegree_eq_zero_of_isUnit hu,add_zero] at he
      omega
  have hAi : Irreducible (A.map (algebraMap E[X] (RatFunc E))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hA
  refine ⟨A,hA,hpos,hd,hc,hAz,?_⟩
  intro Q hQ hQ' hQz
  by_cases hzero : Q=0
  · simp [hzero]
  have hnc := strictEven_resultant_not_coprime φ r m hsmall A Q hA.ne_zero hzero hd hQ hc hQ' hAz hQz
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc E)
  by_contra hnd
  exact hnc (hAi.coprime_iff_not_dvd.mpr hnd)


end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEven_resultant_not_coprime
#print axioms Conjectures.Erdos.P931.strictEven_common_irreducible
