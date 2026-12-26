module
public import Erdos931.Geometry.Strict.StrictTracePoleActual

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K]

/-- A genuine relation with a degree-preserving specialization c*(Z-1)^n
forces the minimal polynomial of the actual rational value to have
nonzero nextCoeff.  No evaluation of arbitrary fractions is assumed. -/
theorem strictTrace_minpoly_nextCoeff_ne_zero (W x : RatFunc K)
    (hW : ¬∃ c : K,W=RatFunc.C c)
    (P : K[X][X]) (n : ℕ) (c : K) (hc : c≠0)
    (hdeg : P.natDegree=n)
    (hspec : P.map (evalRingHom 0)=C c*(X-C 1)^n)
    (hz : strictBivEval W x P=0) :
    (minpoly (IntermediateField.adjoin K {W}) x).nextCoeff≠0 := by
  have hP : P≠0 := by
    intro hn
    rw [hn,Polynomial.map_zero] at hspec
    exact (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (X_sub_C_ne_zero 1))) hspec.symm
  obtain ⟨B,hB,hdiv,hzB⟩ := strictLateFour_actual_irreducible (strictBivEval W x) P hP hz
  have hpos : 0<B.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_le_zero h
    have hv : B.coeff 0≠0 := by
      intro hc
      exact hB.ne_zero (by rw [he,hc,C_0])
    have hz' : aeval W (B.coeff 0)=0 := by
      rw [he] at hzB
      simpa [strictBivEval] using hzB
    exact ((map_ne_zero_iff _ ((transcendental_iff_injective).mp (RatFunc.transcendental_of_ne_C W hW))).mpr hv) hz'
  have hpc := strictTrace_specialized_factor B P hP hdiv hpos c hc n hspec hdeg
  have hprim : B.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro a ha
    obtain ⟨b,hb⟩ := ha
    rcases hB.isUnit_or_isUnit hb with hu|hu
    · exact isUnit_C.mp hu
    · have he := natDegree_mul (show C a≠0 from fun h => hB.ne_zero (hb.trans (by rw [h,zero_mul]))) hu.ne_zero
      rw [← hb,natDegree_C,natDegree_eq_zero_of_isUnit hu,add_zero] at he
      omega
  have heirr : Irreducible (B.map (algebraMap K[X] (RatFunc K))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hB
  let e := RatFunc.algEquivOfTranscendental W (RatFunc.transcendental_of_ne_C W hW)
  let B' := B.map (strictEarlyCoeff W hW)
  have hB' : B'=(B.map (algebraMap K[X] (RatFunc K))).map e.toRingHom := by
    simp [B',Polynomial.map_map,strictEarlyCoeff,e]
  have hirr : Irreducible B' := by
    rw [hB']
    change Irreducible ((Polynomial.mapEquiv e.toRingEquiv) (B.map (algebraMap K[X] (RatFunc K))))
    rw [MulEquiv.irreducible_iff]
    exact heirr
  have hvan : aeval x B'=0 := by
    change eval₂ (algebraMap (IntermediateField.adjoin K {W}) (RatFunc K)) x
      (B.map (strictEarlyCoeff W hW))=0
    rw [eval₂_map]
    have he : (algebraMap (IntermediateField.adjoin K {W}) (RatFunc K)).comp (strictEarlyCoeff W hW)=(aeval W).toRingHom :=
      RingHom.ext (strictEarlyCoeff_eval W hW)
    rw [he]
    exact hzB
  have hmin := minpoly.Irreducible.eq_minpoly hirr hvan
  have hdeg' : B'.natDegree=B.natDegree := natDegree_map_eq_of_injective (strictEarlyCoeff_injective W hW) B
  have hc' : B'.coeff (B'.natDegree-1)≠0 := by
    rw [hdeg',coeff_map]
    exact (map_ne_zero_iff _ (strictEarlyCoeff_injective W hW)).mpr hpc
  intro hnext
  apply hc'
  have hi : IsIntegral (IntermediateField.adjoin K {W}) x := (show IsAlgebraic (IntermediateField.adjoin K {W}) x from ⟨B',hirr.ne_zero,hvan⟩).isIntegral
  have hminpos := minpoly.natDegree_pos hi
  have hBd : B'.natDegree=(minpoly (IntermediateField.adjoin K {W}) x).natDegree := by
    conv_lhs => rw [hmin]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hirr.ne_zero)]
  rw [hBd,hmin,coeff_C_mul,← nextCoeff_of_natDegree_pos hminpos,hnext,mul_zero]

/-- Nonzero trace over the actual base field of F^{-1}, by a polynomial
resultant with complete pole-fibre specialization. -/
theorem strictTracePole_nonzero (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (hdeg : F.denom.natDegree<F.num.natDegree)
    (U V : K[X]) (Q n : ℕ) (hQ : F.denom=(X:K[X])^Q)
    (hqm : Q≤F.num.natDegree) (hU : U.natDegree=n) (hV : V.natDegree=n)
    (hlead : U.leadingCoeff=V.leadingCoeff) (hV0 : V≠0)
    (hval : Q≠0 → U.coeff 0=V.coeff 0 ∧ V.coeff 0≠0) :
    Algebra.trace (IntermediateField.adjoin K {F⁻¹}) (RatFunc K)
      (algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V)≠0 := by
  let W := F⁻¹
  let x := algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V
  have hW : ¬∃ c : K,W=RatFunc.C c := by
    rintro ⟨c,hc⟩
    apply hF
    exact ⟨c⁻¹,by rw [← inv_inv F,show F⁻¹=W from rfl,hc,map_inv₀]⟩
  have hF0 : F≠0 := fun h=>hF ⟨0,by simp [h]⟩
  let P := strictTracePoleRelation F U V
  obtain ⟨c,hc,hspec⟩ := strictTracePoleRelation_special F U V F.num.natDegree Q n rfl hQ hqm hU hV hlead hV0 hval
  have hd := strictTracePoleRelation_degree F U V
  have hrev : F.num.natDegree≤P.natDegree := by
    have h := congrArg Polynomial.natDegree hspec
    rw [natDegree_C_mul hc,natDegree_pow,natDegree_X_sub_C,mul_one] at h
    exact h.symm.trans_le natDegree_map_le
  have hn := strictTrace_minpoly_nextCoeff_ne_zero W x hW P F.num.natDegree c hc (le_antisymm hd hrev) hspec
    (strictTracePoleRelation_vanish F hF0 hdeg U V hV0)
  let _ : FiniteDimensional (IntermediateField.adjoin K {W}) (RatFunc K) :=
    by
      let _ := IntermediateField.adjoin.finiteDimensional (W.isAlgebraic_adjoin_simple_X hW).isIntegral
      exact FiniteDimensional.of_injective (RatFunc.IntermediateField.adjoinXEquiv (IntermediateField.adjoin K {W})).symm.toLinearMap (RatFunc.IntermediateField.adjoinXEquiv (IntermediateField.adjoin K {W})).symm.injective
  rw [trace_eq_finrank_mul_minpoly_nextCoeff]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (neg_ne_zero.mpr hn)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTrace_minpoly_nextCoeff_ne_zero
#print axioms Conjectures.Erdos.P931.strictTracePole_nonzero
