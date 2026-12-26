module
public import Conjectures.Erdos.P931.StrictLateFourAllLengthPrime
public import Conjectures.Erdos.P931.StrictLateFourDoubleShiftTwist

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Genuine mixed-factor condition still to be supplied by the
multiplicative trace projection exclusion, not by a rank hypothesis. -/
def strictLateFourMixedFactorInput (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) : Prop :=
  ∀ A : StrictFactorRing K,Irreducible A→0<A.natDegree→A.natDegree≤6→
    (∀ i,(A.coeff i).natDegree≤3)→
    strictFactorEval F.map G.map (strictTwistedActualRatio k 4 F.map G.map) hF A=0→
    let B := strictReflectedFactor A
    1≤strictFactorYDegree B ∧ 1≤B.natDegree ∧
      (strictFactorYDegree B≠1∨B.natDegree≠1)

theorem strictLateFour_actual_upper (k : ℕ) (F G : InfinityPoleMap K)
    (hk : 25≤k) (hM : 36<F.M) (hMD : F.M<G.M) (hhi : 3*G.M<k*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 4) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hMixed : strictLateFourMixedFactorInput k F G hF) : False := by
  obtain ⟨A,hA,hApos,hAdeg,hAcoeff,hAvan,hdiv⟩ :=
    strictLateFour_actual_commonFactor k F G hF hp hj hinf hfin hgen hM hk hhi
  obtain ⟨hY,hT,h11⟩ := hMixed A hA hApos hAdeg hAcoeff hAvan
  have hnonperiodic (h : K) (hh : h≠0) : ¬Associated (strictFactorShift h A) A :=
    strictActualFactor_nonperiodic k 4 F.map G.map hF hG hgen A hA.ne_zero hAvan
      (by change A.natDegree<max G.M G.Q; omega) h hh
  have hcommon (p : strictLateFourN (K:=K) k F.M G.M 0) :
      A∣strictLateFourTwistedFactorRow k p.val := by
    let q : strictLateFourDoubleSpace (K:=K) k (strictLateFourCap k F.M G.M) :=
      ⟨p.val,by simpa only [strictLateFourN,Nat.sub_zero] using p.property⟩
    exact hdiv q
  exact strictLateFour_factor_upper k F.M G.M A hA hnonperiodic hcommon hY hT h11
    (strictLateFourShiftTransport_actual k F.M G.M) F.M_pos hk hhi

/-- All k≥25 in late four, with the precise remaining prime and
multiplicative-trace projection inputs exposed. No earlier k≤38
bound or any conditional matrix rank/shift assertion is used. -/
theorem strictLateFour_allLength_of_inputs (k : ℕ) (F G : InfinityPoleMap K)
    (hk : 25≤k) (hMD : F.M<G.M)
    (hlo : (k-1)*F.M<4*G.M) (hhi : 3*G.M<k*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 4) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hNagura : strictNagura) (hDisk : strictSmallPrimeDiskInequality k 4 F.M G.M)
    (hMixed : strictLateFourMixedFactorInput k F G hF) : False :=
  strictLateFour_actual_upper k F G hk
    (strictLateFour_allLength_smallPrime_degree k F.M G.M hk F.M_pos hlo hhi hNagura hDisk)
    hMD hhi hp hj hinf hfin hgen hF hG hMixed

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFour_actual_upper
#print axioms Conjectures.Erdos.P931.strictLateFour_allLength_of_inputs
