module
public import Erdos931.Geometry.Strict.StrictOddLinearScalar
public import Erdos931.Geometry.Strict.StrictPeriodicFactorActual

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- A genuine row is the polynomial pair (A,B), with B attached to
Y². Coefficients lie in K(X), before evaluation at F. -/
def strictOddPair {q : ℕ} (v : Fin 3) (p : StrictShiftIndex q 3→RatFunc K) :
    (RatFunc K)[X] := ∑ s : Fin (q+1),monomial s.val (p (s,v))

theorem strictOddPair_coeff {q : ℕ} (v : Fin 3) (p : StrictShiftIndex q 3→RatFunc K)
    (s : Fin (q+1)) : (strictOddPair v p).coeff s.val=p (s,v) := by
  classical
  unfold strictOddPair
  rw [finsetSum_coeff,Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    simp [show t.val≠s.val from fun h=>ht (Fin.ext h)]
  · simp

theorem strictOddPair_degree {q : ℕ} (v : Fin 3) (p : StrictShiftIndex q 3→RatFunc K) :
    (strictOddPair v p).natDegree≤q := by
  unfold strictOddPair
  apply natDegree_sum_le_of_forall_le
  intro s _
  exact (natDegree_monomial_le _).trans (by have := s.isLt; omega)

def strictOddPairLin {q : ℕ} (v : Fin 3) :
    (StrictShiftIndex q 3→RatFunc K)→ₗ[RatFunc K] (RatFunc K)[X] where
  toFun := strictOddPair v
  map_add' _ _ := by simp [strictOddPair,map_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [strictOddPair,Finset.smul_sum,smul_monomial]

variable [CharZero K] [DecidableEq K]

/-- The sole low projection relation obstruction needed for
odd-late proportionality. This is a precise genuine field-degree
condition, not an assumed row rank. -/
def strictOddNoProjection (q : ℕ) (F R : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) : Prop :=
  ∀ P : (RatFunc K)[X], P≠0→P.natDegree≤2*q→eval₂ (strictFactorCoeffEval F hF) R P≠0

variable [IsAlgClosed K]
theorem strictOddPair_actual (k l q j : ℕ) (hq : 3≤q) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (GeneralFirstOrder.exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(GeneralFirstOrder.pole G a:ℤ)*F.M=(G.M:ℤ)*GeneralFirstOrder.pole F a)
    (p : strictOddSpace (K:=K) k l q F.M G.M j) :
    let r := strictAPRationalRatio k l F.map G.map
    let a := fun i=>algebraMap K[X] (RatFunc K) (p.val i)
    eval₂ (strictFactorCoeffEval F.map hF) r (strictOddPair 0 a)+
      G.map^2*eval₂ (strictFactorCoeffEval F.map hF) r (strictOddPair 2 a)=0 := by
  have hv := strictOddSpace_vanishes k l q j hq F G hp he hinf hfin p
  unfold strictGridValue at hv
  rw [Fintype.sum_prod_type] at hv
  simp only [Fin.sum_univ_three] at hv
  have hodd (s : Fin (q+1)) : p.val (s,1)=0 :=
    strictOddSpace_odd_zero k l q F.M G.M j p (s,1) rfl
  simp only [hodd,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at hv
  dsimp only
  unfold strictOddPair
  rw [eval₂_finsetSum,eval₂_finsetSum,Finset.mul_sum,← Finset.sum_add_distrib]
  convert hv using 1
  apply Finset.sum_congr rfl
  intro s _
  have he (t : K[X]) : strictFactorCoeffEval F.map hF (algebraMap K[X] (RatFunc K) t)=aeval F.map t := strictEarlyCoeff_eval F.map hF t
  simp only [eval₂_monomial,he,eval_map,aeval_def]
  norm_num
  ring

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
/-- Cross products of any two actual rational rows vanish identically
as polynomials, once the low Y-free projection is excluded. -/
theorem strictOddPair_cross (q : ℕ) (F G R : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c)
    (hNo : strictOddNoProjection q F R hF)
    (a b : StrictShiftIndex q 3→RatFunc K)
    (ha : eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 0 a)+
      G^2*eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 a)=0)
    (hb : eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 0 b)+
      G^2*eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 b)=0) :
    strictOddPair 0 a*strictOddPair 2 b-strictOddPair 0 b*strictOddPair 2 a=0 := by
  by_contra hn
  have hd : (strictOddPair 0 a*strictOddPair 2 b-strictOddPair 0 b*strictOddPair 2 a).natDegree≤2*q := by
    apply (natDegree_sub_le _ _).trans
    rw [max_le_iff]
    constructor <;> apply natDegree_mul_le.trans <;>
      have h1 := strictOddPair_degree (0:Fin 3) a <;>
      have h2 := strictOddPair_degree (2:Fin 3) a <;>
      have h3 := strictOddPair_degree (0:Fin 3) b <;>
      have h4 := strictOddPair_degree (2:Fin 3) b <;> omega
  apply hNo _ hn hd
  rw [eval₂_sub,eval₂_mul,eval₂_mul]
  linear_combination eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 b)*ha-
    eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 a)*hb

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddPair_coeff
#print axioms Conjectures.Erdos.P931.strictOddPair_degree
#print axioms Conjectures.Erdos.P931.strictOddPair_actual
#print axioms Conjectures.Erdos.P931.strictOddPair_cross
