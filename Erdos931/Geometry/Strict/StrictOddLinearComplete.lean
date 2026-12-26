module
public import Erdos931.Geometry.Strict.StrictOddLinearFiltration
public import Erdos931.Bounds.Lower.StrictOddLinearStrongLower
public import Erdos931.Geometry.Strict.StrictOddLinearFactor
public import Erdos931.Geometry.Strict.StrictOddLinearNonperiodic
public import Erdos931.Geometry.Strict.StrictOddLinearShift

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- All rank/shift geometry of the odd kernel, under only the precise
low projection exclusion and scalar early-degree condition. -/
theorem strictOddKernel_exclusion (k l q : ℕ) (hq : 3≤q) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 2<F.M) (hD : q<G.M)
    (hNo : strictOddNoProjection q F.map (strictAPRationalRatio k l F.map G.map) hF)
    (hLower : q*q<Module.finrank K (strictOddSpace (K:=K) k l q F.M G.M 0)) : False := by
  let N := fun j=>strictOddSpace (K:=K) k l q F.M G.M j
  have hdim (j : ℕ) : Module.finrank K (N 0)≤Module.finrank K (N j)+j*q := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := strictOddSpace_loss k l q j hq F G hF hG hp he hinf hfin hgen hM hNo
      change Module.finrank K (N j)≤Module.finrank K (N (j+1))+q at h
      rw [Nat.succ_mul]
      omega
  have hN : 0<Module.finrank K (N q) := by
    have h := hdim q
    change q*q<Module.finrank K (N 0) at hLower
    omega
  have hex : ∃ p : N q,p.val≠0 := by
    by_contra! hz
    have hbot : N q=⊥ := by
      apply le_antisymm _ bot_le
      intro p hp
      change p=0
      exact hz ⟨p,hp⟩
    rw [hbot,finrank_bot] at hN
    omega
  obtain ⟨p,hp0⟩ := hex
  let r : N 0 := ⟨strictGridShift (2:K) (-(k:K)-1) ((k:K)-1) p.val,
    strictOddShift_mem k l q F.M G.M p⟩
  let P := strictOddWRow k p.val
  let Q := strictOddWRow k r.val
  let R := strictTwistedActualRatio k l F.map G.map
  let ev := strictFactorEval F.map (G.map^2) R hF
  have hP : P≠0 := strictOddWRow_nonzero k p.val
    (fun s=>strictOddSpace_odd_zero k l q F.M G.M q p (s,1) rfl) hp0
  have hPv : ev P=0 := strictOddWRow_actual k l q q hq F G hF hp he hinf hfin p
  have hQv : ev Q=0 := strictOddWRow_actual k l q 0 hq F G hF hp he hinf hfin r
  obtain ⟨A,hA,hAP,hAv⟩ := strictLateFour_actual_irreducible ev P hP hPv
  have hAdeg : A.natDegree≤q := (natDegree_le_of_dvd hAP hP).trans (strictOddWRow_degree k p.val).1
  have hY : 0<strictFactorYDegree A := strictOddFactor_positive q F.map (G.map^2) R hF
    (strictOddNoProjection_twist k l q F.map G.map hF hNo) A hA.ne_zero hAdeg hAv
  have hAQ : A∣Q := strictOddW_common q F.map (G.map^2) R hF
    (strictOddNoProjection_twist k l q F.map G.map hF hNo)
    (strictOddTwist k p.val) (strictOddTwist k r.val) hP hPv hQv A hA hY hAP
  let c := algebraMap K[X] (RatFunc K) ((X-C ((k:K)-1))^(q+1))
  have hc : c≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
    (pow_ne_zero _ (X_sub_C_ne_zero _))
  have hshift : Q=C (C c)*(strictFactorShift 2 P-P) :=
    strictOddWRow_shift k 2 (-(k:K)-1) ((k:K)-1) (strictAPRootPoly_shift_pos k) p.val
  have hAd : A∣strictFactorShift 2 P-P := by
    rw [hshift] at hAQ
    rcases hA.prime.dvd_mul.mp hAQ with hunit|hdiv
    · exact False.elim (hA.not_isUnit (isUnit_of_dvd_unit hunit (isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))))
    · exact hdiv
  have hAshift : A∣strictFactorShift 2 P := by
    have h := dvd_add hAd hAP
    rwa [sub_add_cancel] at h
  have hAS : strictFactorShift 2 A∣strictFactorShift 2 P := map_dvd (strictFactorShift 2) hAP
  have hnon : ¬Associated (strictFactorShift 2 A) A :=
    strictOddActualFactor_nonperiodic k l F.map G.map hF hG hgen A hA.ne_zero hAv
      (hAdeg.trans_lt (hD.trans_le (le_max_left _ _))) 2 (by norm_num)
  have hrel : IsRelPrime A (strictFactorShift 2 A) :=
    hA.isRelPrime_iff_not_dvd.mpr fun hd=>
      hnon (hA.associated_of_dvd (strictFactorShift_irreducible 2 hA) hd).symm
  have hprod := hrel.mul_dvd hAshift hAS
  have hsp : strictFactorShift 2 P≠0 :=
    (map_ne_zero_iff _ (strictFactorShiftEquiv 2).injective).mpr hP
  obtain ⟨U,hU⟩ := hprod
  have hUn : U≠0 := by intro hz; exact hsp (by rw [hU,hz,mul_zero])
  have hdeg := (strictOddWRow_degree k p.val).2
  change strictFactorYDegree P≤1 at hdeg
  have hdeg' : strictFactorYDegree (strictFactorShift 2 P)≤1 := by
    rw [strictFactorShift_YDegree]
    exact hdeg
  rw [hU,strictFactorYDegree_mul _ U
      (mul_ne_zero hA.ne_zero (strictFactorShift_irreducible 2 hA).ne_zero) hUn,
    strictFactorYDegree_mul _ _ hA.ne_zero (strictFactorShift_irreducible 2 hA).ne_zero,
    strictFactorShift_YDegree] at hdeg'
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddKernel_exclusion
