module
public import Conjectures.Erdos.P931.LowerEndpointSevenTraces
public import Conjectures.Erdos.P931.UpperEndpointRealTransport

/-! Signed actual shared-point coefficients for seven-three, with
the same endpoint identity constant used by all three actual traces. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial UpperEndpoint
open scoped BigOperators
noncomputable section

def sevenResidueWeight (j i : ℕ) : ℂ :=
  (-1:ℂ)^j*(if i=1 then -2 else 1)/(Nat.choose 6 j:ℂ)

theorem seven_signed_residue (j i : ℕ) (hj : j≤6) (hi : i<3)
    (c e u : ℂ)
    (h : endpointLabelFactor (consecutiveLabels (K:=ℂ) 7) (j:ℂ) =
      c*e*endpointLabelFactor (consecutiveLabels (K:=ℂ) 3) (i:ℂ)*u) :
    e*(c/360*u)=sevenResidueWeight j i := by
  have hF := endpointLabelFactor_consecutive (K:=ℂ) j (6-j)
  have hG := endpointLabelFactor_consecutive (K:=ℂ) i (2-i)
  rw [Nat.add_sub_of_le hj] at hF
  rw [Nat.add_sub_of_le (by omega : i≤2)] at hG
  have hGne : endpointLabelFactor (consecutiveLabels (K:=ℂ) 3) (i:ℂ)≠0 := by
    rw [hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  calc
    _ = endpointLabelFactor (consecutiveLabels (K:=ℂ) 7) (j:ℂ) /
        (360*endpointLabelFactor (consecutiveLabels (K:=ℂ) 3) (i:ℂ)) := by
      rw [h]
      field_simp [hGne]
    _ = _ := by
      rw [hF,hG,sevenResidueWeight]
      interval_cases j <;> interval_cases i <;> norm_num [Nat.choose]

/-- Sign-preserving coefficients under real reduced-map normalization. -/
theorem sevenRatios_real (F G : RatFunc ℂ) (hF : conjRat F=F) (hG : conjRat G=G) :
    (G.num.leadingCoeff/F.num.leadingCoeff^2).im=0 ∧
      (G.num.coeff 0/(F.num.coeff 0)^2).im=0 := by
  constructor
  · apply (conjAe_fixed_iff _).mp
    rw [map_div₀,map_pow,
      (conjAe_fixed_iff _).mpr (conjFixed_leading F hF),
      (conjAe_fixed_iff _).mpr (conjFixed_leading G hG)]
  · apply (conjAe_fixed_iff _).mp
    rw [map_div₀,map_pow,
      (conjAe_fixed_iff _).mpr ((conjFixed_realCoeffs F hF).1 0),
      (conjAe_fixed_iff _).mpr ((conjFixed_realCoeffs G hG).1 0)]

/-- The actual traces and signed local residues are obtained together
from the original normalized sharing hypotheses. -/
structure SevenTraceData (F G : RatFunc ℂ) where
  c : ℂ
  H : ℂ[X]
  P : ℂ[X]
  Q : ℂ[X]
  Hdeg : H.natDegree≤2
  Hcoeff : H.coeff 2=1/(180*(G.num.leadingCoeff/F.num.leadingCoeff^2)^2)
  Pdeg : P.natDegree≤2
  Pcoeff : F.denom.natDegree=0 → P.coeff 2=G.num.leadingCoeff/F.num.leadingCoeff^2
  Qdeg : Q.natDegree≤4
  Qcoeff : Q.coeff 4=(G.num.leadingCoeff/F.num.leadingCoeff^2)^2
  Heval : ∀ v, H.eval v=sevenAverage F (fun t=>(c/360)*endpointEulerAt G t) v
  Peval : ∀ v, P.eval v=sevenAverage F (fun t=>G.num.eval t/G.denom.eval t) v
  Qeval : ∀ v, Q.eval v=sevenAverage F (fun t=>(G.num.eval t/G.denom.eval t)^2) v
  signed : ∀ j : ℕ,j≤6 → ∀ i : ℕ,i<3 → ∀ a,
    a∈(F.num-C (j:ℂ)*F.denom).roots →
    a∈(G.num-C (i:ℂ)*G.denom).roots →
    (rootMultiplicity a (F.num-C (j:ℂ)*F.denom):ℂ)*
      (c/360*endpointEulerAt G a)=sevenResidueWeight j i
  exclusive_zero : ∀ j : ℕ,j≤6 → ∀ a, a∈(F.num-C (j:ℂ)*F.denom).roots →
    (¬∃ i : ℕ,i<3 ∧ a∈(G.num-C (i:ℂ)*G.denom).roots) →
    a=0 ∧ F.denom.natDegree=0 ∧ G.denom.natDegree=0 ∧ endpointEulerAt G a=0

theorem actualSevenTraceData (F G : RatFunc ℂ)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : G.num.natDegree=2*F.num.natDegree)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 7, a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3, a∈(G.num-C i*G.denom).roots) :
    Nonempty (SevenTraceData F G) := by
  classical
  have hend : (consecutiveLabels (K:=ℂ) 7).card*F.num.natDegree=
      (consecutiveLabels (K:=ℂ) 3).card*G.num.natDegree+F.num.natDegree := by
    rw [consecutiveLabels_card,consecutiveLabels_card,hdeg]
    omega
  obtain ⟨c,hc,hID,hres⟩ := actualRatFunc_endpoint_residue F G _ _ hFroots hGroots hF hG hmode hshare hend
  obtain ⟨ha,hb⟩ := sevenRatios_real F G hFre hGre
  obtain ⟨H,P,Q,hHd,hHc,hPd,hPc,hQd,hQc,hHe,hPe,hQe⟩ :=
    actualSevenTraces F G _ _ c hFroots hGroots hF hG hmode hdeg
      (consecutiveLabels_card 7) (consecutiveLabels_card 3) hID ha hb
  refine ⟨⟨c,H,P,Q,hHd,hHc,hPd,hPc,hQd,hQc,hHe,hPe,hQe,?_ ,?_⟩⟩
  · intro j hj i hi a hja hia
    exact seven_signed_residue j i hj hi c _ _
      (hres _ (consecutiveLabels_mem_cast j 7 (by omega))
        _ (consecutiveLabels_mem_cast i 3 hi) a hja hia)
  · intro j hj z hz hnone
    have hzero : z=0 := by
      by_contra! hne
      obtain ⟨i,hi,hiz⟩ := hshare z hne
        ⟨(j:ℂ),consecutiveLabels_mem_cast j 7 (by omega),hz⟩
      obtain ⟨i',hi',hcast⟩ := Finset.mem_image.mp hi
      exact hnone ⟨i',Finset.mem_range.mp hi',by rwa [hcast]⟩
    subst z
    have hfd : F.denom.natDegree=0 := by
      by_contra! hne
      have hr : (0:ℂ)∈(FiberNewtonTrace.fibrePolynomial F.num F.denom.natDegree (j:ℂ)).roots := by
        rwa [FiberNewtonTrace.fibrePolynomial,← ratFunc_denom_eq_X_pow F hFroots]
      exact (fibre_root_nonzero F.num F.denom.natDegree
        (ratFunc_num_constant_ne_zero F hFroots (Nat.pos_of_ne_zero hne))
        (Nat.pos_of_ne_zero hne) (j:ℂ) 0 hr) rfl
    have hgd : G.denom.natDegree=0 := by
      rcases hmode with h|h
      · exact h.2
      · omega
    exact ⟨rfl,hfd,hgd,by simp [endpointEulerAt,endpointEuler,hgd]⟩

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.seven_signed_residue
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenRatios_real
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualSevenTraceData
