module
public import Erdos931.Geometry.Strict.StrictEvenLinearScalar
public import Erdos931.Geometry.Strict.StrictEvenLinearRow
public import Erdos931.Geometry.Strict.StrictEvenLinearFactorCore

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Genuine common irreducible factor for all actual even cubic
parity rows. No projection rank or resultant nonzero is assumed. -/
theorem strictEven_actual_commonFactor (k l : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hk : 25≤k) (hl : l=6∨l=8) (hM : 6*(l-3)<F.M) :
    ∃ A : StrictFactorRing K,Irreducible A ∧ 0<A.natDegree ∧ A.natDegree≤3 ∧
      (∀ i,(A.coeff i).natDegree≤l-3) ∧
      strictFactorEval F.map G.map (strictTwistedActualRatio k l F.map G.map) hF A=0 ∧
      ∀ p : strictEvenSpace (K:=K) k l F.M G.M 0,A∣strictRectTwistedRow k p.val := by
  let N := strictEvenSpace (K:=K) k l F.M G.M 0
  have hdim : 0<Module.finrank K N := by
    rcases hl with rfl|rfl
    · exact (show 0<9 by decide).trans (strictEvenSpace_lower_six k F.M G.M hk F.M_pos)
    · exact (show 0<18 by decide).trans (strictEvenSpace_lower_eight k F.M G.M hk F.M_pos)
  have hex : ∃ p : N,p.val≠0 := by
    by_contra! hz
    have he : N=⊥ := by
      apply le_antisymm _ bot_le
      intro p hp
      change p=0
      exact hz ⟨p,hp⟩
    rw [he,finrank_bot] at hdim
    omega
  obtain ⟨p,hp0⟩ := hex
  let P := strictRectTwistedRow k p.val
  have hP : P≠0 := strictRectTwistedRow_nonzero k p.val hp0
  have hPd := strictRectTwistedRow_degree k p.val
  have hp' : ∀ i,(P.coeff i).natDegree≤l-3 := by
    have he' := (strictFactorYDegree_le_iff _ _).mp hPd.2
    intro i
    exact (he' i).trans (by omega)
  let φ := eval₂RingHom (strictFactorCoeffEval F.map hF) G.map
  let r := strictTwistedActualRatio k l F.map G.map
  have hsmall : ∀ P : (RatFunc K)[X],P≠0→P.natDegree≤6*(l-3)→φ P≠0 := by
    intro Q hQ hQd hzero
    let τ := (RatFunc.algEquivOfTranscendental F.map (RatFunc.transcendental_of_ne_C F.map hF)).toRingHom
    let R := Q.map τ
    have hR : R≠0 := (Polynomial.map_ne_zero_iff (RatFunc.algEquivOfTranscendental F.map
      (RatFunc.transcendental_of_ne_C F.map hF)).injective).mpr hQ
    have hRz : aeval G.map R=0 := by
      unfold R
      rw [aeval_def,eval₂_map]
      exact hzero
    have hd := strictPrimitive_degree_of_relation F.map G.map hgen R hR hRz
    have hRd : R.natDegree≤6*(l-3) := natDegree_map_le.trans hQd
    change max F.M F.Q≤R.natDegree at hd
    omega
  have hPz : (P.map φ).eval r=0 := by
    rw [eval_map]
    exact strictEvenTwistedRow_actual k l 0 F G hF hp he hinf hfin p
  obtain ⟨A,hA,hpos,hdeg,hcoeff,hAz,hdiv⟩ := strictEven_common_irreducible φ r (l-3)
    hsmall P hP hPd.1 hp' hPz
  have hAz' : strictFactorEval F.map G.map r hF A=0 := by
    change eval₂ φ r A=0
    rwa [eval_map] at hAz
  refine ⟨A,hA,hpos,hdeg,hcoeff,hAz',?_⟩
  intro q
  have hqd := strictRectTwistedRow_degree k q.val
  apply hdiv _ hqd.1 ((strictFactorYDegree_le_iff _ _).mp (hqd.2.trans (by omega)))
  rw [eval_map]
  exact strictEvenTwistedRow_actual k l 0 F G hF hp he hinf hfin q

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEven_actual_commonFactor
