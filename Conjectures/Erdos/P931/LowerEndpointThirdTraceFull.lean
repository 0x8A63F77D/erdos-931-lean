module
public import Conjectures.Erdos.P931.LowerEndpointThirdTrace

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Retain, rather than kill, the actual exclusive-root contribution to the
third trace. This is the version needed for the five-early-label exception. -/
theorem actualEndpointThirdTrace_full (F G : RatFunc K) (L q : ℕ) (hq : q=3 ∨ q=4)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree)
    (R : K[X]) (hdeg : R.natDegree+2*L/q<L) :
    endpointSharedSum F G L q (fun j i a=>
      (-1:K)^j*(Nat.choose L j:K)*R.eval (j:K)*
        (endpointMultiplicity F j a:K)*(algebraMap ℚ K (lateWeight q i.val-1))) +
      (∑ j∈Finset.range (L+1), ∑ a∈endpointExclusiveCell F G q j,
        (-1:K)^j*(Nat.choose L j:K)*R.eval (j:K)*
          (endpointMultiplicity F j a:K)*
            ((endpointLateQuadraticNum G q).eval a/a^(2*G.denom.natDegree))) = 0 := by
  have hq' : 0<q := by rcases hq with rfl|rfl <;> omega
  have hM : 0<F.num.natDegree := by omega
  have heq : L*F.num.natDegree=q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  obtain ⟨_,_,_,_,hLate,_⟩ := actualEndpointMarkerGeometry F G L q hq'
    hFroots hGroots hF hG hmode hshare hend
  let P := endpointLateQuadraticNum G q
  obtain ⟨T,hT,hEval⟩ := normalizedFractionTrace_degree F G P 2 hFroots hF hG hmode
    (endpointLateQuadratic_degree G q hG)
  have ht := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree L q
    T.natDegree hM hq' heq hT
  have hST : (R*T).natDegree<L :=
    natDegree_mul_le.trans_lt ((Nat.add_le_add_left ht _).trans_lt hdeg)
  have hAlt := endpointAlternatingSum (R*T) L hST
  unfold endpointSharedSum
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j∈Finset.range (L+1),(-1:K)^j*(Nat.choose L j:K)*
        R.eval (j:K)*T.eval (j:K) := by
      apply Finset.sum_congr rfl
      intro j hj
      let W : K→K := fun a=>(endpointMultiplicity F j a:K)*
        (P.eval a/a^(2*G.denom.natDegree))
      let b : K := (-1:K)^j*(Nat.choose L j:K)*R.eval (j:K)
      have hpart := endpointEarlyFibre_partition F G q j W hGroots hG
        (fun i a ha=>(hLate i.val i.isLt a ha).1)
      have htrace : T.eval (j:K)=
          ∑ a∈(F.num-C (j:K)*F.denom).roots.toFinset,W a := hEval _
      change _=b*T.eval (j:K)
      rw [htrace,← hpart,mul_add]
      simp only [Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a ha
        have hmark := (Finset.mem_filter.mp ha).1
        have han := (hLate i.val i.isLt a (Multiset.mem_toFinset.mp hmark)).1
        have hw := endpointLateQuadratic_atMark G q i.val a hq i.isLt hGroots hG han
          (Multiset.mem_toFinset.mp hmark)
        change P.eval a/a^(2*G.denom.natDegree)=_ at hw
        simp only [W,b,hw]
        ring
      · apply Finset.sum_congr rfl
        intro a _
        simp only [W,b,P]
        ring
    _ = 0 := by
      simpa only [eval_mul,mul_assoc] using hAlt

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualEndpointThirdTrace_full
