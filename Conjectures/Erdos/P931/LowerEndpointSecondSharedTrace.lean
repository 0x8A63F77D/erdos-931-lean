module
public import Conjectures.Erdos.P931.LowerEndpointSharedTrace

/-!
# Reverse trace over the same genuine shared cells

Every cell is a literal intersection of the roots of two reduced
fibre polynomials. At the lower endpoint the late roots are simple
and carry unique early labels. Both traces therefore use the same
finite cells, without postulating a feasible multiplicity table.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The distinct roots carrying the two actual target labels. -/
def endpointSharedCell (F G : RatFunc K) (j i : ℕ) : Finset K :=
  (G.num-C (i:K)*G.denom).roots.toFinset.filter
    (fun a => a∈(F.num-C (j:K)*F.denom).roots)

/- A point in the marked fibre has the indicated value of the
actual reduced rational map. -/
omit [CharZero K] [DecidableEq K] in
theorem normalizedMapAt_mark [IsAlgClosed K] (F : RatFunc K) (a v : K)
    (hFroots : ∀ z∈F.denom.roots,z=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (ha : a≠0) (hm : a∈(F.num-C v*F.denom).roots) :
    normalizedMapAt F a=v := by
  have hden : F.denom=X^F.denom.natDegree := ratFunc_denom_eq_X_pow F hFroots
  have hf : F.num-C v*F.denom≠0 := by
    rw [hden,← fibrePolynomial]
    exact fibrePolynomial_nonzero F.num F.denom.natDegree hF v
  have hr := (mem_roots hf).mp hm
  have hv : F.num.eval a=v*F.denom.eval a := by
    simpa only [Polynomial.IsRoot,eval_sub,eval_mul,eval_C,sub_eq_zero] using hr
  have hd : F.denom.eval a≠0 := by
    rw [hden,eval_pow,eval_X]
    exact pow_ne_zero _ ha
  exact (div_eq_iff hd).mpr hv

/- The total multiplicity of every finite fibre is the degree of
the reduced numerator, when the finite poles are normalized. -/
omit [CharZero K] in
theorem endpointFibre_totalMultiplicity [IsAlgClosed K] (F : RatFunc K) (v : K)
    (hFroots : ∀ z∈F.denom.roots,z=0)
    (hF : F.denom.natDegree<F.num.natDegree) :
    ∑ a∈(F.num-C v*F.denom).roots.toFinset,
      rootMultiplicity a (F.num-C v*F.denom)=F.num.natDegree := by
  have hc : (F.num-C v*F.denom).roots.card=F.num.natDegree := by
    rw [ratFunc_denom_eq_X_pow F hFroots,← fibrePolynomial,
      IsAlgClosed.card_roots_eq_natDegree,fibrePolynomial_degree F.num _ hF]
  rw [← hc]
  simp only [← count_roots]
  exact Multiset.toFinset_sum_count_eq _

/-- Regroup a genuine late fibre into its unique early labelled cells.
The caller supplies the marker facts proved by actualEndpointMarkerGeometry,
not a table of multiplicities. The weights may live in any additive monoid. -/
theorem endpointLateFibre_regroup [IsAlgClosed K] {V : Type*} [AddCommMonoid V]
    (F G : RatFunc K) (L i : ℕ) (U : K→V) (W : ℕ→K→V)
    (hFroots : ∀ z∈F.denom.roots,z=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hshared : ∀ a∈(G.num-C (i:K)*G.denom).roots,
      a≠0 ∧ ∃ j : ℕ, j ≤ L ∧ a∈(F.num-C (j:K)*F.denom).roots)
    (hW : ∀ (j : ℕ) (a : K), a∈(F.num-C (j:K)*F.denom).roots → a≠0 → W j a=U a) :
    ∑ a∈(G.num-C (i:K)*G.denom).roots.toFinset,U a =
      ∑ j∈Finset.range (L+1),∑ a∈endpointSharedCell F G j i,W j a := by
  simp only [endpointSharedCell,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hne,j,hj,hja⟩ := hshared a (Multiset.mem_toFinset.mp ha)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left hja,hW j a hja hne]
  · intro j' _ hjne
    apply ite_eq_right
    intro hja'
    exact hjne (Nat.cast_injective
      ((normalizedMapAt_mark F a (j':K) hFroots hF hne hja').symm.trans
        (normalizedMapAt_mark F a (j:K) hFroots hF hne hja)))

/- The actual shared cell counts are bounded by their early fibre
multiplicities. This uses inclusion, not assumed feasibility. -/
omit [CharZero K] in
theorem endpointCell_card_le_earlyMultiplicity [IsAlgClosed K]
    (F G : RatFunc K) (j i : ℕ)
    (hFroots : ∀ z∈F.denom.roots,z=0)
    (hF : F.denom.natDegree<F.num.natDegree) :
    (endpointSharedCell F G j i).card ≤
      ∑ a∈endpointSharedCell F G j i,rootMultiplicity a (F.num-C (j:K)*F.denom) := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro a ha
  have hm := (Finset.mem_filter.mp ha).2
  have hf : F.num-C (j:K)*F.denom≠0 := by
    rw [ratFunc_denom_eq_X_pow F hFroots,← fibrePolynomial]
    exact fibrePolynomial_nonzero F.num F.denom.natDegree hF (j:K)
  exact (rootMultiplicity_pos hf).mpr ((mem_roots hf).mp hm)

/-- Actual second complementary trace and exact cardinality of the
same cell set, at the endpoint. All late multiplicities equal one by
the proved endpoint numerator identity. In particular qD=LM is
strictly positive. The quantification over A is uniform. -/
theorem actualSecondTrace_shared [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ) (hq : 0<q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) :
    (∀ A : K[X], A.natDegree*F.num.natDegree<2*G.num.natDegree →
      ∑ i : Fin q,∑ j∈Finset.range (L+1),
        ∑ _a∈endpointSharedCell F G j i.val,
          A.eval ((L:K)-2*(j:K))*
            (binomialWeight (K:=K) q i-(Nat.choose (2*(q-1)) (q-1):K)/(q:K))=0) ∧
    (∑ i : Fin q,∑ j∈Finset.range (L+1),(endpointSharedCell F G j i.val).card)=
      L*F.num.natDegree ∧ 0<L*F.num.natDegree := by
  obtain ⟨c,hc,hID,hW,hLate,hzero⟩ := actualEndpointMarkerGeometry F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  have hgeom (i : Fin q) : ∀ a∈(G.num-C (i.val:K)*G.denom).roots,
      a≠0 ∧ ∃ j : ℕ, j ≤ L ∧ a∈(F.num-C (j:K)*F.denom).roots := by
    intro a ha
    obtain ⟨hne,hs,hj⟩ := hLate i.val i.isLt a ha
    exact ⟨hne,hj⟩
  have hM : L*F.num.natDegree=q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  refine ⟨?_ ,?_ ,?_⟩
  · intro A hdeg
    have hr := actualReverseTrace_cancellation F G A L q hq hFroots
      hGroots hF hG hmode hdeg
    have heq (i : Fin q) :
        (∑ a∈(G.num-C (i.val:K)*G.denom).roots.toFinset,
          (rootMultiplicity a (G.num-C (i.val:K)*G.denom):K)*
            A.eval ((L:K)-2*normalizedMapAt F a)) =
          ∑ j∈Finset.range (L+1),∑ _a∈endpointSharedCell F G j i.val,
            A.eval ((L:K)-2*(j:K)) := by
      calc
        _ = ∑ a∈(G.num-C (i.val:K)*G.denom).roots.toFinset,
            A.eval ((L:K)-2*normalizedMapAt F a) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(hLate _ i.isLt a (Multiset.mem_toFinset.mp ha)).2.1,Nat.cast_one,one_mul]
        _ = _ := by
          apply endpointLateFibre_regroup F G L i.val _ _ hFroots hF (hgeom i)
          intro j a hj ha
          rw [normalizedMapAt_mark F a (j:K) hFroots hF ha hj]
    simp_rw [heq,Finset.mul_sum] at hr
    convert hr using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  · have hcD (i : Fin q) :
        (G.num-C (i.val:K)*G.denom).roots.toFinset.card=G.num.natDegree := by
      have hsum := endpointFibre_totalMultiplicity G (i.val:K) hGroots hG
      rw [← hsum,Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro a ha
      exact (hLate _ i.isLt a (Multiset.mem_toFinset.mp ha)).2.1.symm
    have hc (i : Fin q) : (∑ j∈Finset.range (L+1),
        (endpointSharedCell F G j i.val).card)=G.num.natDegree := by
      have hr := endpointLateFibre_regroup F G L i.val
        (fun _ => (1:ℕ)) (fun _ _ => (1:ℕ)) hFroots hF (hgeom i) (fun _ _ _ _ => rfl)
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hr
      exact hr.symm.trans (hcD i)
    simp_rw [hc]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact hM.symm
  · rw [hM]
    exact Nat.mul_pos hq (by omega)

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.normalizedMapAt_mark
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointFibre_totalMultiplicity
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateFibre_regroup
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointCell_card_le_earlyMultiplicity
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualSecondTrace_shared
