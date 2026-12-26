module
public import Conjectures.Erdos.P931.LowerEndpointSevenScalar

/-! Discharge every scalar hypothesis of the seven-three exclusion
from actual fibre data. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial UpperEndpoint
noncomputable section

theorem sevenHole {F G : RatFunc ℂ} (D : SevenTraceData F G)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) :
    ∃ hole : ℕ, hole≤7 ∧ (hole≤6 → F.denom.natDegree=0) ∧
      ∀ j≤6,j≠hole → sevenRowComplete F G j := by
  classical
  by_cases hex : ∃ j≤6,¬sevenRowComplete F G j
  · obtain ⟨hole,hh,hn⟩ := hex
    have hpt : ∃ a∈markedFibre F hole,¬∃ i : ℕ,i<3 ∧ a∈markedFibre G i := by
      by_contra! hc
      exact hn hc
    obtain ⟨a,ha,han⟩ := hpt
    have hex0 := D.exclusive_zero hole hh a (Multiset.mem_toFinset.mp ha)
      (by simpa only [markedFibre,Multiset.mem_toFinset] using han)
    have hz : (0:ℂ)∈markedFibre F hole := by rwa [hex0.1] at ha
    refine ⟨hole,by omega,fun _=>hex0.2.1,?_⟩
    intro j hj hne z hza
    by_contra! hnot
    have hz0 := (D.exclusive_zero j hj z (Multiset.mem_toFinset.mp hza)
      (by rintro ⟨i,hi,hiz⟩; exact hnot i hi (Multiset.mem_toFinset.mpr hiz))).1
    have hzj : (0:ℂ)∈markedFibre F j := by rwa [hz0] at hza
    have e1 := markedFibre_normalizedValue F j 0 hzj hFroots hF
    have e2 := markedFibre_normalizedValue F hole 0 hz hFroots hF
    exact hne (Nat.cast_injective (e1.symm.trans e2))
  · refine ⟨7,le_rfl,by omega,?_⟩
    intro j hj _
    by_contra hn
    exact hex ⟨j,hj,hn⟩

theorem quadratic_eval_re (P : ℂ[X]) (hP : P.natDegree≤2) (x : ℝ) :
    (P.eval (x:ℂ)).re=(P.coeff 0).re+(P.coeff 1).re*x+(P.coeff 2).re*x^2 := by
  rw [eval_eq_sum_range' (by omega : P.natDegree<3) (x:ℂ)]
  norm_num [Finset.sum_range_succ,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    ← Complex.ofReal_pow,Complex.add_re]

theorem quartic_mean_diff (Q : ℂ[X]) (hQ : Q.natDegree≤4) :
    (Q.eval 0+Q.eval 6)/2-(9/4)*((Q.eval 1+Q.eval 5)/2)+(5/4)*Q.eval 3=
      45*Q.coeff 4 := by
  rw [eval_eq_sum_range' (by omega : Q.natDegree<5) 0,
    eval_eq_sum_range' (by omega : Q.natDegree<5) 6,
    eval_eq_sum_range' (by omega : Q.natDegree<5) 1,
    eval_eq_sum_range' (by omega : Q.natDegree<5) 5,
    eval_eq_sum_range' (by omega : Q.natDegree<5) 3]
  norm_num [Finset.sum_range_succ]
  ring

theorem quartic_mean_diff_re (Q : ℂ[X]) (hQ : Q.natDegree≤4) :
    ((Q.eval 0).re+(Q.eval 6).re)/2-(9/4)*(((Q.eval 1).re+(Q.eval 5).re)/2)+
      (5/4)*(Q.eval 3).re=45*(Q.coeff 4).re := by
  have h := congrArg Complex.re (quartic_mean_diff Q hQ)
  norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re] at h ⊢
  linarith only [h]

/-- Complete normalized actual 7+3 lower-endpoint exclusion. It
uses the real reduced maps and their true shared marks, with no
extra finite or moment premise. -/
theorem actualRatFunc_lowerEndpoint_seven (F G : RatFunc ℂ)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 7, a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3, a∈(G.num-C i*G.denom).roots)
    (hend : 7*F.num.natDegree=3*G.num.natDegree+F.num.natDegree) : False := by
  have hdeg : G.num.natDegree=2*F.num.natDegree := by omega
  obtain ⟨D⟩ := actualSevenTraceData F G hFre hGre hFroots hGroots hF hG hmode hdeg hshare
  let a := (G.num.leadingCoeff/F.num.leadingCoeff^2).re
  let b := (D.P.coeff 1).re+6*a
  let g := (D.P.coeff 0).re+3*(D.P.coeff 1).re+9*a-1
  let s : ℕ→ℝ := fun j=>(D.P.eval (j:ℂ)).re-1
  let q : ℕ→ℝ := fun j=>(D.Q.eval (j:ℂ)).re-2*(D.P.eval (j:ℂ)).re+1
  let h : ℕ→ℝ := fun j=>(D.H.eval (j:ℂ)).re
  have ha := (sevenRatios_real F G hFre hGre).1
  have hare : G.num.leadingCoeff/F.num.leadingCoeff^2=(a:ℂ) := by
    apply Complex.ext
    · rfl
    · exact ha.trans (Complex.ofReal_im a).symm
  obtain ⟨hole,hh,hzero,hcomp⟩ := sevenHole D hFroots hF
  have hL7 := actualSeven_L7 D hFroots hF hG hFre hGre
  have hmid := sevenH_mid_bound D hFroots hF
  apply seven_scalar_exclusion a b g s q h hole hh hL7
  · exact hmid
  · have he := quadratic_mean_diff D.H D.Hdeg
    rw [D.Hcoeff,hare] at he
    have hr := congrArg Complex.re he
    have h1 : ((D.H.eval 1+D.H.eval 5)/2-D.H.eval 3).re =
        ((D.H.eval 1).re+(D.H.eval 5).re)/2-(D.H.eval 3).re := by simp
    have h2 : (4*(1/(180*(a:ℂ)^2))).re=1/(45*a^2) := by
      norm_cast
      ring
    rw [h1,h2] at hr
    simpa only [h,Nat.cast_ofNat,Nat.cast_one] using hr
  · have hq' := quartic_mean_diff_re D.Q D.Qdeg
    rw [D.Qcoeff,hare,← Complex.ofReal_pow,Complex.ofReal_re] at hq'
    have hp' := quartic_mean_diff_re D.P (D.Pdeg.trans (by decide))
    rw [coeff_eq_zero_of_natDegree_lt (D.Pdeg.trans_lt (by decide : 2<4)),
      Complex.zero_re,mul_zero] at hp'
    dsimp only [q]
    push_cast
    linarith only [hq',hp']
  · intro hh' j hj
    have hc := D.Pcoeff (hzero hh')
    have hc' : (D.P.coeff 2).re=a := congrArg Complex.re hc
    have he := quadratic_eval_re D.P D.Pdeg (j:ℝ)
    rw [hc'] at he
    push_cast at he
    dsimp only [s,b,g]
    rw [he]
    ring
  · intro j hj hn
    exact sevenRow_moments D hFroots hGroots hF hG j (hcomp j hj hn)
  · intro j hj hn
    exact sevenRow_L8 D hFroots hGroots hF hG j hj (hcomp j (by omega) hn)

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenHole
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_seven
