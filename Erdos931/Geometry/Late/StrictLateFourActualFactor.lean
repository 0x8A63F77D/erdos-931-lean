module
public import Erdos931.Geometry.Late.StrictLateFourFactor
public import Erdos931.Geometry.Late.StrictLateFourVanishing
public import Erdos931.Geometry.Strict.StrictPeriodicFactorActual

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
variable {E : Type*} [Field E]

/-- The genuine fourteen columns as a polynomial in Z over E[Y]. -/
def strictLateFourRow (p : Fin 14→E) : E[X][X] :=
  ∑ i, monomial (strictLateFourS i) (monomial (strictLateFourV i) (p i))

theorem strictLateFourRow_degree (p : Fin 14→E) :
    (strictLateFourRow p).natDegree≤6 ∧ ∀ i,((strictLateFourRow p).coeff i).natDegree≤3 := by
  constructor
  · unfold strictLateFourRow
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by unfold strictLateFourS; have := i.isLt; omega)
  · intro i
    unfold strictLateFourRow
    rw [finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [coeff_monomial_apply]
    split_ifs
    · apply (natDegree_monomial_le _).trans
      have h := j.isLt
      unfold strictLateFourV strictLateFourS
      omega
    · simp

theorem strictLateFourRow_coeff (p : Fin 14→E) (i : Fin 14) :
    ((strictLateFourRow p).coeff (strictLateFourS i)).coeff (strictLateFourV i)=p i := by
  classical
  simp only [strictLateFourRow,finsetSum_coeff,coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hd : strictLateFourS j≠strictLateFourS i ∨ strictLateFourV j≠strictLateFourV i := by
      by_contra! h
      apply hj
      apply Fin.ext
      unfold strictLateFourS strictLateFourV at h
      omega
    rcases hd with hs|hv
    · rw [ite_eq_right hs,coeff_zero]
    · by_cases hs : strictLateFourS j=strictLateFourS i
      · rw [ite_eq_left hs,coeff_monomial_apply,ite_eq_right hv]
      · rw [ite_eq_right hs,coeff_zero]
  · simp

theorem strictLateFourRow_injective : Function.Injective (strictLateFourRow (E:=E)) := by
  intro p q h
  funext i
  rw [← strictLateFourRow_coeff p i,h,strictLateFourRow_coeff q i]

theorem strictLateFourRow_eval {L : Type*} [Field L] (φ : E→+*L) (g r : L)
    (p : Fin 14→E) :
    ((strictLateFourRow p).map (Polynomial.eval₂RingHom φ g)).eval r=
      ∑ i,φ (p i)*g^strictLateFourV i*r^strictLateFourS i := by
  unfold strictLateFourRow
  rw [Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp [eval_monomial,eval₂_monomial]

variable [CharZero E] [DecidableEq E] [IsAlgClosed E]

/-- The actual row twisted by the early root-product in every Z layer. -/
def strictLateFourTwistedFactorRow (k : ℕ) (p : Fin 14→E[X]) : (RatFunc E)[X][X] :=
  strictLateFourRow (fun i=>algebraMap E[X] (RatFunc E) (p i * strictAPRootPoly k^strictLateFourS i))

omit [CharZero E] [DecidableEq E] [IsAlgClosed E] in
theorem strictLateFourTwistedFactorRow_nonzero (k : ℕ) (p : Fin 14→E[X]) (hp : p≠0) :
    strictLateFourTwistedFactorRow k p≠0 := by
  intro h
  apply hp
  funext i
  have he := strictLateFourRow_coeff (fun i=>algebraMap E[X] (RatFunc E) (p i*strictAPRootPoly k^strictLateFourS i)) i
  change ((strictLateFourTwistedFactorRow k p).coeff _).coeff _=_ at he
  rw [h,coeff_zero,coeff_zero] at he
  have hz := (map_eq_zero_iff _ (RatFunc.algebraMap_injective E)).mp he.symm
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (strictAPRootPoly_monic k).ne_zero)

theorem strictLateFourTwistedFactorRow_eval (k : ℕ) (F G : InfinityPoleMap E)
    (hF : ¬∃ c : E,F.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 4) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictLateFourDoubleSpace (K:=E) k (strictLateFourCap k F.M G.M)) :
    strictFactorEval F.map G.map (strictTwistedActualRatio k 4 F.map G.map) hF
      (strictLateFourTwistedFactorRow k p.val)=0 := by
  unfold strictFactorEval
  change eval₂ (Polynomial.eval₂RingHom (strictFactorCoeffEval F.map hF) G.map) _ _=0
  rw [← eval_map]
  unfold strictLateFourTwistedFactorRow
  rw [strictLateFourRow_eval]
  have he (q : E[X]) : strictFactorCoeffEval F.map hF (algebraMap E[X] (RatFunc E) q)=aeval F.map q :=
    strictEarlyCoeff_eval F.map hF q
  have hv := strictLateFour_vanishes k F G hp hj hinf hfin p
  convert hv using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he,map_mul,map_pow,strictTwistedActualRatio,div_pow]
  rw [aeval_def]
  field_simp [pow_ne_zero (strictLateFourS i) (strictRootEval_nonzero k F.map hF)]

/-- Actual nonzero double-grid kernel supplies a single irreducible
factor shared by every twisted kernel row, over K(X).
No common factor or irreducibility premise is assumed. -/
theorem strictLateFour_actual_commonFactor (k : ℕ) (F G : InfinityPoleMap E)
    (hF : ¬∃ c : E,F.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 4) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin E ({F.map,G.map}:Set (RatFunc E))=⊤)
    (hM : 36<F.M) (hk : 25≤k) (hhi : 3*G.M<k*F.M) :
    ∃ A : (RatFunc E)[X][X],Irreducible A ∧ 0<A.natDegree ∧ A.natDegree≤6 ∧
      (∀ i,(A.coeff i).natDegree≤3) ∧
      strictFactorEval F.map G.map (strictTwistedActualRatio k 4 F.map G.map) hF A=0 ∧
      ∀ p : strictLateFourDoubleSpace (K:=E) k (strictLateFourCap k F.M G.M),
        A∣strictLateFourTwistedFactorRow k p.val := by
  let N := strictLateFourDoubleSpace (K:=E) k (strictLateFourCap k F.M G.M)
  have hr := strictLateFourDoubleSpace_lower (K:=E) k F.M G.M F.M_pos hk hhi
  have hn : Nontrivial N := by
    by_contra! hn
    have he : Module.finrank E N=0 := Module.finrank_zero_of_subsingleton
    change 60≤Module.finrank E N at hr
    omega
  let _ : Nontrivial N := hn
  obtain ⟨p,hp0⟩ := exists_ne (0:N)
  have hp0' : p.val≠0 := by intro h; exact hp0 (Subtype.ext h)
  let P := strictLateFourTwistedFactorRow k p.val
  let φ := Polynomial.eval₂RingHom (strictFactorCoeffEval F.map hF) G.map
  let r := strictTwistedActualRatio k 4 F.map G.map
  let e := RatFunc.algEquivOfTranscendental F.map (RatFunc.transcendental_of_ne_C F.map hF)
  have hsmall (q : (RatFunc E)[X]) (hq : q≠0) (hd : q.natDegree≤36) : φ q≠0 := by
    intro h
    have he : (q.map e.toRingHom)≠0 := (Polynomial.map_ne_zero_iff e.injective).mpr hq
    have hzero : aeval G.map (q.map e.toRingHom)=0 := by
      change eval₂ (algebraMap (IntermediateField.adjoin E {F.map}) (RatFunc E)) G.map (q.map e.toRingHom)=0
      rw [eval₂_map]
      exact h
    have hdeg := strictPrimitive_degree_of_relation F.map G.map hgen (q.map e.toRingHom) he hzero
    rw [natDegree_map_eq_of_injective (f:=e.toRingHom) e.injective] at hdeg
    change max F.M F.Q≤q.natDegree at hdeg
    omega
  have hrow (q : N) : ((strictLateFourTwistedFactorRow k q.val).map φ).eval r=0 := by
    simpa [φ,r,strictFactorEval,eval_map] using strictLateFourTwistedFactorRow_eval k F G hF hp hj hinf hfin q
  obtain ⟨A,hA,hpos,hdeg,hc,hz,hd⟩ := strictLateFour_common_irreducible φ r hsmall P
    (strictLateFourTwistedFactorRow_nonzero k p.val hp0')
    (strictLateFourRow_degree _).1 (strictLateFourRow_degree _).2
    (hrow p)
  refine ⟨A,hA,hpos,hdeg,hc,?_,fun q=>hd _ (strictLateFourRow_degree _).1
    (strictLateFourRow_degree _).2 (hrow q)⟩
  simpa [φ,r,strictFactorEval,eval_map] using hz

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourRow_degree
#print axioms Conjectures.Erdos.P931.strictLateFourRow_coeff
#print axioms Conjectures.Erdos.P931.strictLateFourRow_injective
#print axioms Conjectures.Erdos.P931.strictLateFourRow_eval
#print axioms Conjectures.Erdos.P931.strictLateFourTwistedFactorRow_nonzero
#print axioms Conjectures.Erdos.P931.strictLateFourTwistedFactorRow_eval
#print axioms Conjectures.Erdos.P931.strictLateFour_actual_commonFactor
