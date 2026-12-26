module
public import Conjectures.Erdos.P931.LowerEndpointSecondSharedTrace

/-!
# A common actual grid and the lower-endpoint multiplicity budget

The two complementary traces use the same cells, which partition the
shared roots of every early fibre. Each unshared early root lies at
the allowed exclusive parameter. Keeping this part rather than dropping
it proves the exact identity

    total shared excess multiplicity + exclusive multiplicity = M.

The resulting structure packages both actual trace identities and
this budget, ready for the scalar inequalities. No real ordering on K,
and no hypothesis about a formally feasible grid, are used here.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/- The same shared cell can be selected from either fibre. -/
omit [CharZero K] in
theorem endpointSharedCell_eq_early (F G : RatFunc K) (j i : ℕ) :
    endpointSharedCell F G j i =
      (F.num-C (j:K)*F.denom).roots.toFinset.filter
        (fun a => a∈(G.num-C (i:K)*G.denom).roots) := by
  ext a
  simp only [endpointSharedCell,Finset.mem_filter,Multiset.mem_toFinset,and_comm]

/-- Actual early multiplicity at a shared or exclusive mark. -/
def endpointMultiplicity (F : RatFunc K) (j : ℕ) (a : K) : ℕ :=
  rootMultiplicity a (F.num-C (j:K)*F.denom)

/-- The early marker points not in any late labelled fibre. -/
def endpointExclusiveCell (F G : RatFunc K) (q j : ℕ) : Finset K :=
  (F.num-C (j:K)*F.denom).roots.toFinset.filter
    (fun a => ¬∃ i : Fin q,a∈(G.num-C (i.val:K)*G.denom).roots)

/-- Every shared-grid sum is defined on literal roots of the same
two maps. Early rows are the outer index; the late labels use Fin q. -/
def endpointSharedSum {V : Type*} [AddCommMonoid V]
    (F G : RatFunc K) (L q : ℕ) (W : ℕ→Fin q→K→V) : V :=
  ∑ j∈Finset.range (L+1),∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,W j i a

def endpointExclusiveMultiplicity (F G : RatFunc K) (L q : ℕ) : ℕ :=
  ∑ j∈Finset.range (L+1),∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a

/- The first trace's indicator sum is literally a sum over these
same cells. No multiplicity information is altered. -/
omit [CharZero K] in
theorem endpointFirstTrace_regroup (F G : RatFunc K) (q j : ℕ) :
    (∑ a∈(F.num-C (j:K)*F.denom).roots.toFinset,
      ∑ i∈Finset.range q,
        if a∈(G.num-C (i:K)*G.denom).roots then
          (Nat.choose (q-1) i:K)^2/(endpointMultiplicity F j a:K)
        else 0) =
    ∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
      binomialWeight (K:=K) q i/(endpointMultiplicity F j a:K) := by
  simp only [binomialWeight]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ a∈endpointSharedCell F G j i,
    (Nat.choose (q-1) i:K)^2/(endpointMultiplicity F j a:K)),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [endpointSharedCell_eq_early,Finset.sum_filter]

/- Any actual shared point has positive early multiplicity. -/
omit [CharZero K] in
theorem endpointMultiplicity_pos [IsAlgClosed K] (F G : RatFunc K) (j i : ℕ) (a : K)
    (hFroots : ∀ z∈F.denom.roots,z=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (ha : a∈endpointSharedCell F G j i) : 0<endpointMultiplicity F j a := by
  have hm := (Finset.mem_filter.mp ha).2
  have hf : F.num-C (j:K)*F.denom≠0 := by
    rw [ratFunc_denom_eq_X_pow F hFroots,← fibrePolynomial]
    exact fibrePolynomial_nonzero F.num F.denom.natDegree hF (j:K)
  exact (rootMultiplicity_pos hf).mpr ((mem_roots hf).mp hm)

/-- Partition the full early fibre, with arbitrary additive weights,
into its shared cells and the actual exclusive part. The nonzero
parameter fact for late marks is proved at the endpoint by
actualEndpointMarkerGeometry. -/
theorem endpointEarlyFibre_partition [IsAlgClosed K] {V : Type*} [AddCommMonoid V]
    (F G : RatFunc K) (q j : ℕ) (W : K→V)
    (hGroots : ∀ z∈G.denom.roots,z=0)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hLate : ∀ i : Fin q,∀ a∈(G.num-C (i.val:K)*G.denom).roots,a≠0) :
    (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,W a)+
      (∑ a∈endpointExclusiveCell F G q j,W a)=
        ∑ a∈(F.num-C (j:K)*F.denom).roots.toFinset,W a := by
  simp only [endpointSharedCell_eq_early,endpointExclusiveCell,Finset.sum_filter]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∃ i : Fin q,a∈(G.num-C (i.val:K)*G.denom).roots
  · obtain ⟨i,hi⟩ := h
    have hh : ∃ i : Fin q,a∈(G.num-C (i.val:K)*G.denom).roots := ⟨i,hi⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [ite_eq_left hi,ite_eq_right (fun h=>h hh),add_zero]
    · intro i' _ hne
      apply ite_eq_right
      intro hi'
      have hane := hLate i a hi
      have hz := (normalizedMapAt_mark G a (i'.val:K) hGroots hG hane hi').symm.trans
        (normalizedMapAt_mark G a (i.val:K) hGroots hG hane hi)
      exact hne (Fin.ext (Nat.cast_injective hz))
  · have hsum :
      (∑ i : Fin q,if a∈(G.num-C (i.val:K)*G.denom).roots then W a else 0)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (fun hi=>h ⟨i,hi⟩)
    rw [hsum,ite_eq_left h,zero_add]

/-- The exact row budgets, including all multiplicity at an exclusive
root, and the global excess multiplicity identity. -/
theorem endpointMultiplicity_budget [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hLate : ∀ i : Fin q,∀ a∈(G.num-C (i.val:K)*G.denom).roots,a≠0)
    (hcount : endpointSharedSum F G L q (fun _ _ _=>(1:ℕ))=L*F.num.natDegree) :
    (∀ j : ℕ,
      (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,endpointMultiplicity F j a)+
        (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)=F.num.natDegree) ∧
    endpointSharedSum F G L q (fun j _ a=>endpointMultiplicity F j a-1)+
      endpointExclusiveMultiplicity F G L q=F.num.natDegree := by
  have hrow (j : ℕ) :
      (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,endpointMultiplicity F j a)+
        (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)=F.num.natDegree := by
    rw [endpointEarlyFibre_partition F G q j (endpointMultiplicity F j) hGroots hG hLate]
    exact endpointFibre_totalMultiplicity F (j:K) hFroots hF
  refine ⟨hrow,?_⟩
  have htotal :
      endpointSharedSum F G L q (fun j _ a=>endpointMultiplicity F j a)+
        endpointExclusiveMultiplicity F G L q=(L+1)*F.num.natDegree := by
    unfold endpointSharedSum endpointExclusiveMultiplicity
    rw [← Finset.sum_add_distrib]
    simp_rw [hrow]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  have hsplit :
      endpointSharedSum F G L q (fun j _ a=>endpointMultiplicity F j a-1)+
        endpointSharedSum F G L q (fun _ _ _=>(1:ℕ))=
        endpointSharedSum F G L q (fun j _ a=>endpointMultiplicity F j a) := by
    unfold endpointSharedSum
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a ha
    have hm := endpointMultiplicity_pos F G j i.val a hFroots hF ha
    omega
  rw [hcount] at hsplit
  rw [← hsplit,Nat.add_mul,one_mul] at htotal
  omega

local notation "ι" => (algebraMap K[X] (RatFunc K))

/-- The actual lower-endpoint inputs for the scalar proof. These are
derived from the maps, not assumed in place of that geometry. -/
structure EndpointGridData (F G : RatFunc K) (L q : ℕ) where
  c : K
  trace : K[X]
  c_nonzero : c≠0
  endpoint_identity : endpointRFProduct F (consecutiveLabels (L+1))=
    ι (C c)*endpointRFProduct G (consecutiveLabels q)*endpointRFEuler F
  trace_degree : F.num.natDegree*trace.natDegree ≤ 2*G.num.natDegree
  actual_trace : ∀ v, trace.eval v =
    ∑ a∈(F.num-C v*F.denom).roots.toFinset,
      (rootMultiplicity a (F.num-C v*F.denom):K)*(endpointNormalizedW L q c G a)^2
  first_trace : ∀ j : ℕ,j ≤ L →
    (Nat.choose L j:K)^2*trace.eval (j:K)=
      ∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
        binomialWeight (K:=K) q i/(endpointMultiplicity F j a:K)
  second_trace : ∀ A : K[X],A.natDegree*F.num.natDegree<2*G.num.natDegree →
    endpointSharedSum F G L q (fun j i _=>
      A.eval ((L:K)-2*(j:K))*
        (binomialWeight (K:=K) q i-(Nat.choose (2*(q-1)) (q-1):K)/(q:K)))=0
  multiplicity_pos : ∀ j i a,a∈endpointSharedCell F G j i → 0<endpointMultiplicity F j a
  shared_count : endpointSharedSum F G L q (fun _ _ _=>(1:ℕ))=L*F.num.natDegree
  shared_count_pos : 0<L*F.num.natDegree
  row_budget : ∀ j : ℕ,
    (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,endpointMultiplicity F j a)+
      (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)=F.num.natDegree
  loss_exact : endpointSharedSum F G L q (fun j _ a=>endpointMultiplicity F j a-1)+
    endpointExclusiveMultiplicity F G L q=F.num.natDegree
  loss_le : endpointSharedSum F G L q (fun j _ a=>endpointMultiplicity F j a-1)≤F.num.natDegree
  exclusive_at_zero : ∀ j : ℕ,j ≤ L → ∀ a∈endpointExclusiveCell F G q j,a=0

/-- From the same original actual RatFunc lower-endpoint hypotheses,
obtain both complementary traces on one grid, the shared count, and
the exact budget allowing the exclusive root. This theorem stops at
the scalar proof interface; it does not assert lower-endpoint exclusion. -/
theorem actualEndpointGridData [IsAlgClosed K]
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
    Nonempty (EndpointGridData F G L q) := by
  obtain ⟨c,T,hc,hID,hdeg,hEval,hFirst⟩ := actualFirstTrace_shared F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  obtain ⟨hSecond,hCard,hPos⟩ := actualSecondTrace_shared F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  obtain ⟨c',hc',hID',hW,hLate,hzero⟩ := actualEndpointMarkerGeometry F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  have hcount : endpointSharedSum F G L q (fun _ _ _=>(1:ℕ))=L*F.num.natDegree := by
    simp only [endpointSharedSum,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [Finset.sum_comm]
    exact hCard
  obtain ⟨hrow,hloss⟩ := endpointMultiplicity_budget F G L q hFroots hGroots hF hG
    (fun i a ha=>(hLate i.val i.isLt a ha).1) hcount
  refine ⟨{
    c := c
    trace := T
    c_nonzero := hc
    endpoint_identity := hID
    trace_degree := hdeg
    actual_trace := hEval
    first_trace := ?_
    second_trace := ?_
    multiplicity_pos := fun j i a ha=>endpointMultiplicity_pos F G j i a hFroots hF ha
    shared_count := hcount
    shared_count_pos := hPos
    row_budget := hrow
    loss_exact := hloss
    loss_le := by omega
    exclusive_at_zero := ?_ }⟩
  · intro j hj
    exact (hFirst j hj).trans (endpointFirstTrace_regroup F G q j)
  · intro A hA
    unfold endpointSharedSum
    rw [Finset.sum_comm]
    exact hSecond A hA
  · intro j hj a ha
    have hm := Finset.mem_filter.mp ha
    have hnone : ¬∃ i : ℕ,i<q ∧ a∈(G.num-C (i:K)*G.denom).roots := by
      intro h
      obtain ⟨i,hi,hia⟩ := h
      exact hm.2 ⟨⟨i,hi⟩,hia⟩
    exact (hzero j hj a (Multiset.mem_toFinset.mp hm.1) hnone).1

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointSharedCell_eq_early
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointFirstTrace_regroup
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointMultiplicity_pos
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEarlyFibre_partition
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointMultiplicity_budget
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualEndpointGridData
