module
public import Erdos931.Geometry.Strict.StrictOddLinearPair
public import Erdos931.Geometry.Late.StrictLateFourFactorDegree

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Twisted coefficient row, H(X)^s in the actual T layer. -/
def strictOddTwist {q : ℕ} (k : ℕ) (p : StrictShiftIndex q 3→K[X]) :
    StrictShiftIndex q 3→RatFunc K :=
  fun i=>algebraMap K[X] (RatFunc K) (p i*(strictAPRootPoly k)^i.1.val)

/-- W=Y² is now the formal inner variable. The actual polynomial is
linear in W, even though its true evaluation is at G². -/
def strictOddW (A B : (RatFunc K)[X]) : StrictFactorRing K :=
  Bivariate.swap (C A+C B*X)

theorem strictOddW_coeff (A B : (RatFunc K)[X]) (s v : ℕ) :
    ((strictOddW A B).coeff s).coeff v=
      if v=0 then A.coeff s else if v=1 then B.coeff s else 0 := by
  rw [strictOddW,strictFactorSwap_coeff,coeff_add,coeff_C,coeff_C_mul_X]
  by_cases h0 : v=0
  · subst v; simp
  · by_cases h1 : v=1
    · subst v; simp
    · simp [h0,h1]

theorem strictOddW_degree (A B : (RatFunc K)[X]) (q : ℕ)
    (ha : A.natDegree≤q) (hb : B.natDegree≤q) :
    (strictOddW A B).natDegree≤q ∧ strictFactorYDegree (strictOddW A B)≤1 := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro s hs
    ext v
    rw [strictOddW_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt (ha.trans_lt hs),
      coeff_eq_zero_of_natDegree_lt (hb.trans_lt hs)]
    simp
  · rw [strictFactorYDegree_le_iff]
    intro s
    rw [natDegree_le_iff_coeff_eq_zero]
    intro v hv
    rw [strictOddW_coeff]
    simp [show v≠0 by omega,show v≠1 by omega]

theorem strictOddW_eval (F G R : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (A B : (RatFunc K)[X]) :
    strictFactorEval F G R hF (strictOddW A B)=
      eval₂ (strictFactorCoeffEval F hF) R A+G*eval₂ (strictFactorCoeffEval F hF) R B := by
  have he (P : (RatFunc K)[X]) : Bivariate.swap (C P)=P.map C := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [C_add,map_add,Polynomial.map_add,hp,hq]
    | monomial n a =>
      rw [show C (monomial n a)=monomial 0 (monomial n a) from rfl,
        Bivariate.swap_monomial_monomial,map_monomial]
      simp
  have hX : Bivariate.swap (X:(RatFunc K)[X][X])=C X := by
    rw [← monomial_one_one_eq_X,show (1:(RatFunc K)[X])=monomial 0 1 by simp,
      Bivariate.swap_monomial_monomial]
    simp [monomial_one_one_eq_X]
  rw [strictOddW,map_add,map_mul,he,he,hX,map_add,map_mul]
  have hv (P : (RatFunc K)[X]) :
      strictFactorEval F G R hF (P.map C)=eval₂ (strictFactorCoeffEval F hF) R P := by
    unfold strictFactorEval
    change eval₂ (eval₂RingHom (strictFactorCoeffEval F hF) G) R (P.map C)=_
    rw [eval₂_map]
    congr 1
    ext c
    simp
  rw [hv,hv]
  unfold strictFactorEval
  simp
  ring

def strictOddWRow {q : ℕ} (k : ℕ) (p : StrictShiftIndex q 3→K[X]) : StrictFactorRing K :=
  strictOddW (strictOddPair 0 (strictOddTwist k p)) (strictOddPair 2 (strictOddTwist k p))

theorem strictOddWRow_degree {q : ℕ} (k : ℕ) (p : StrictShiftIndex q 3→K[X]) :
    (strictOddWRow k p).natDegree≤q ∧ strictFactorYDegree (strictOddWRow k p)≤1 :=
  strictOddW_degree _ _ q (strictOddPair_degree _ _) (strictOddPair_degree _ _)

theorem strictOddWRow_nonzero {q : ℕ} (k : ℕ) (p : StrictShiftIndex q 3→K[X])
    (hodd : ∀ s : Fin (q+1),p (s,1)=0) (hp : p≠0) : strictOddWRow k p≠0 := by
  intro hz
  apply hp
  funext i
  obtain ⟨s,v⟩ := i
  have hn (a : Fin 3) (h : strictOddTwist k p (s,a)=0) : p (s,a)=0 := by
    unfold strictOddTwist at h
    exact (mul_eq_zero.mp ((map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp h)).resolve_right
      (pow_ne_zero _ (strictAPRootPoly_monic k).ne_zero)
  fin_cases v
  · change p (s,0)=0
    apply hn 0
    have h := congrArg (fun P : StrictFactorRing K=>(P.coeff s.val).coeff 0) hz
    rw [strictOddWRow,strictOddW_coeff,ite_eq_left rfl,strictOddPair_coeff,coeff_zero,coeff_zero] at h
    exact h
  · exact hodd s
  · change p (s,2)=0
    apply hn 2
    have h := congrArg (fun P : StrictFactorRing K=>(P.coeff s.val).coeff 1) hz
    rw [strictOddWRow,strictOddW_coeff,ite_eq_right (by decide : (1:ℕ)≠0),ite_eq_left rfl,
      strictOddPair_coeff,coeff_zero,coeff_zero] at h
    exact h

variable [CharZero K] [DecidableEq K]

omit [CharZero K] in
theorem strictOddTwist_eval {q : ℕ} (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (v : Fin 3) (p : StrictShiftIndex q 3→K[X]) :
    eval₂ (strictFactorCoeffEval F hF) (strictTwistedActualRatio k l F G)
      (strictOddPair v (strictOddTwist k p))=
    eval₂ (strictFactorCoeffEval F hF) (strictAPRationalRatio k l F G)
      (strictOddPair v (fun i=>algebraMap K[X] (RatFunc K) (p i))) := by
  unfold strictOddPair
  rw [eval₂_finsetSum,eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro s _
  rw [eval₂_monomial,eval₂_monomial]
  have he (t : K[X]) : strictFactorCoeffEval F hF (algebraMap K[X] (RatFunc K) t)=aeval F t :=
    strictEarlyCoeff_eval F hF t
  unfold strictOddTwist
  rw [he,he,map_mul,map_pow,strictTwistedActualRatio,div_pow]
  field_simp [pow_ne_zero _ (strictRootEval_nonzero k F hF)]

variable [IsAlgClosed K]

theorem strictOddWRow_actual (k l q j : ℕ) (hq : 3≤q) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictOddSpace (K:=K) k l q F.M G.M j) :
    strictFactorEval F.map (G.map^2) (strictTwistedActualRatio k l F.map G.map) hF
      (strictOddWRow k p.val)=0 := by
  rw [strictOddWRow,strictOddW_eval,strictOddTwist_eval,strictOddTwist_eval]
  exact strictOddPair_actual k l q j hq F G hF hp he hinf hfin p

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddW_degree
#print axioms Conjectures.Erdos.P931.strictOddWRow_nonzero
#print axioms Conjectures.Erdos.P931.strictOddTwist_eval
#print axioms Conjectures.Erdos.P931.strictOddWRow_actual
