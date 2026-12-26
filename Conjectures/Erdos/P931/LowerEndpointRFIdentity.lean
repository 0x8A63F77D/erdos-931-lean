module
public import Conjectures.Erdos.P931.LowerEndpointIdentity

/-!
# Lift the endpoint identity to the actual RatFunc

The factor product is literally the product of F minus each label,
and the Euler derivative is the numerator quotient of tF'. In a
single-pole normalization both finite denominator exponents are zero.
In an equal-order two-pole normalization they are half the full
degrees, hence the endpoint numerator equality implies the precise
denominator exponent equality. Nothing is asserted about global
normalization outside of the explicit actual pole/mark hypotheses.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

local notation "ι" => (algebraMap K[X] (RatFunc K))

def endpointRFProduct (F : RatFunc K) (S : Finset K) : RatFunc K :=
  ∏ i∈S,(F-ι (C i))

/-- This is t times the actual rational derivative (with the same
quotient-rule numerator as the existing series derivative). -/
def endpointRFEuler (F : RatFunc K) : RatFunc K :=
  ι X*(ι (F.num.derivative*F.denom-F.num*F.denom.derivative)/ι (F.denom^2))

theorem endpointRFProduct_fraction [IsAlgClosed K] (F : RatFunc K)
    (hroots : ∀ a∈F.denom.roots,a=0) (S : Finset K) :
    endpointRFProduct F S =
      ι (endpointMarkProduct F.num F.denom.natDegree S) /
        ι (X^(F.denom.natDegree*S.card)) := by
  classical
  let d := F.denom.natDegree
  have hn : ι ((X:K[X])^d)≠0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (pow_ne_zero _ X_ne_zero)
  have hF := ratFunc_bipolar_fraction F hroots
  have hi (i : K) : F-ι (C i) =
      ι (fibrePolynomial F.num d i)/ι ((X:K[X])^d) := by
    calc
      _ = ι F.num/ι ((X:K[X])^d)-ι (C i) := by
        conv_lhs => rw [hF]
      _ = _ := by
        rw [fibrePolynomial,map_sub,map_mul,sub_div,mul_div_cancel_right₀ _ hn]
  unfold endpointRFProduct
  simp_rw [hi]
  rw [Finset.prod_div_distrib,← map_prod,Finset.prod_const,← map_pow,← pow_mul]
  rfl

theorem endpointEuler_quotient_numerator (p : K[X]) (d : ℕ) :
    X*(p.derivative*X^d-p*(X^d).derivative)=X^d*endpointEuler p d := by
  cases d with
  | zero => simp [endpointEuler]
  | succ d =>
    rw [endpointEuler,derivative_X_pow_succ,pow_succ]
    push_cast
    ring

theorem endpointRFEuler_fraction [IsAlgClosed K] (F : RatFunc K)
    (hroots : ∀ a∈F.denom.roots,a=0) :
    endpointRFEuler F =
      ι (endpointEuler F.num F.denom.natDegree)/ι (X^F.denom.natDegree) := by
  let d := F.denom.natDegree
  have hden : F.denom=X^d := ratFunc_denom_eq_X_pow F hroots
  have hn : ι ((X:K[X])^d)≠0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (pow_ne_zero _ X_ne_zero)
  conv_lhs =>
    rw [endpointRFEuler,hden,← mul_div_assoc,← map_mul,endpointEuler_quotient_numerator]
  change ι ((X:K[X])^d*endpointEuler F.num d)/ι (((X:K[X])^d)^2) =
    ι (endpointEuler F.num d)/ι ((X:K[X])^d)
  have hn' : (ι (X:K[X]))^d≠0 := by
    simpa only [map_pow] using hn
  simp only [map_mul,map_pow,pow_two]
  exact mul_div_mul_left _ _ hn'

/-- The pole modes of the normalized map imply the denominator equality.
In particular the double-pole case uses equal orders at both poles. -/
theorem endpointDenominator_exponent (M D d e k l : ℕ)
    (hmode : (d=0 ∧ e=0) ∨ (M=2*d ∧ D=2*e))
    (hend : k*M=l*D+M) : d*k=e*l+d := by
  rcases hmode with ⟨rfl,rfl⟩|⟨hM,hD⟩
  · simp
  · have hh : 2*(d*k)=2*(e*l+d) := by
      calc
        _ = k*(2*d) := by ring
        _ = l*(2*e)+2*d := by simpa only [hM,hD] using hend
        _ = _ := by ring
    omega

/-- Actual normalized RatFunc endpoint identity H(F)=c*L(G)*tF'.
The sharing condition is on the real finite fibre polynomials
F.num-i*F.denom and G.num-j*G.denom. It allows the exclusive mark
only at zero, as in the single-pole normalization. -/
theorem actualRatFunc_endpoint_identity [IsAlgClosed K] [CharZero K]
    (F G : RatFunc K) (S T : Finset K)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ i∈S, a∈(F.num-C i*F.denom).roots) →
      ∃ j∈T, a∈(G.num-C j*G.denom).roots)
    (hend : S.card*F.num.natDegree=T.card*G.num.natDegree+F.num.natDegree) :
    ∃ c : K, c≠0 ∧ endpointRFProduct F S =
      ι (C c)*endpointRFProduct G T*endpointRFEuler F := by
  classical
  let d := F.denom.natDegree
  let e := G.denom.natDegree
  have hdenF : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
  have hdenG : G.denom=X^e := ratFunc_denom_eq_X_pow G hGroots
  have hs : ∀ a, a∈(endpointMarkProduct F.num d S).roots → a≠0 →
      a∈(endpointMarkProduct G.num e T).roots := by
    intro a ha haz
    obtain ⟨i,hi,hr,_⟩ := endpointMarkProduct_root F.num d hF
      (ratFunc_num_constant_ne_zero F hFroots) S a ha
    have hri : a∈(F.num-C i*F.denom).roots := by
      rwa [hdenF,← fibrePolynomial]
    obtain ⟨j,hj,hrj⟩ := hshare a haz ⟨i,hi,hri⟩
    have hj' : a∈(fibrePolynomial G.num e j).roots := by
      rwa [fibrePolynomial,← hdenG]
    have hdvd : fibrePolynomial G.num e j∣endpointMarkProduct G.num e T := by
      exact Finset.dvd_prod_of_mem (fun j=>fibrePolynomial G.num e j) hj
    exact Multiset.mem_of_le (roots.le_of_dvd (endpointMarkProduct_nonzero G.num e hG T) hdvd) hj'
  obtain ⟨c,hc,hID⟩ := endpointNumerator_identity F.num G.num d e hF hG
    (ratFunc_num_constant_ne_zero F hFroots) S T hs hend
  have hden := endpointDenominator_exponent F.num.natDegree G.num.natDegree
    d e S.card T.card hmode hend
  refine ⟨c,hc,?_⟩
  rw [endpointRFProduct_fraction F hFroots S,endpointRFProduct_fraction G hGroots T,
    endpointRFEuler_fraction F hFroots,hID]
  change ι (C c*(endpointMarkProduct G.num e T*endpointEuler F.num d))/
      ι ((X:K[X])^(d*S.card)) =
    ι (C c)*(ι (endpointMarkProduct G.num e T)/ι ((X:K[X])^(e*T.card)))*
      (ι (endpointEuler F.num d)/ι ((X:K[X])^d))
  simp only [hden,pow_add,map_mul]
  rw [mul_assoc (ι (C c)),div_mul_div_comm,← mul_div_assoc]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRFProduct_fraction
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRFEuler_fraction
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_endpoint_identity
