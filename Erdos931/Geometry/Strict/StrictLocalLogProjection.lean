module
public import Erdos931.Geometry.Strict.StrictLocalProjectionActual
public import Erdos931.Geometry.Late.StrictLateFourLogTower

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K]

/-- The reciprocal form of a product of linear logarithm factors. -/
def strictReverseLogPolynomial (s : List K) : K[X] :=
  (s.map fun a=>1-C a*X).prod

theorem strictReverseLogPolynomial_eval (g : RatFunc K) (hg : g≠0) (s : List K) :
    aeval g⁻¹ (strictReverseLogPolynomial s)=g⁻¹^s.length*strictLogValue g s := by
  induction s with
  | nil => simp [strictReverseLogPolynomial,strictLogValue]
  | cons a s ih =>
    change aeval g⁻¹ ((1-C a*X)*strictReverseLogPolynomial s)=
      g⁻¹^(s.length+1)*((g-algebraMap K (RatFunc K) a)*strictLogValue g s)
    rw [map_mul,map_sub,map_one,map_mul,aeval_C,aeval_X,ih,pow_succ]
    field_simp

variable [CharZero K] [IsAlgClosed K]

/-- Local projection for any actual logarithmic residue product whose
logarithmic derivative belongs to the intermediate field. No bound on
the full rational degree of the logarithm argument is needed. -/
theorem strictLocalLog_degree (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (h : RatFunc K) (c : K) (s t : List K) (hlen : s.length=t.length)
    (hd : strictDerivationBy F.map (strictLogValue G.map s/strictLogValue G.map t)=
      (algebraMap K (RatFunc K) c*h)*(strictLogValue G.map s/strictLogValue G.map t))
    (n : ℕ) (ho : ¬(X:K[X])^(n+1)∣strictReverseLogPolynomial s-strictReverseLogPolynomial t) :
    Module.finrank (IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))) (RatFunc K)≤n := by
  let E := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
  let U := strictTraceProduct G.map s
  let V := strictTraceProduct G.map t
  let x := strictLogValue G.map s/strictLogValue G.map t
  let δ := strictDerivationBy F.map
  let a : E := ⟨algebraMap K (RatFunc K) c*h,
    E.mul_mem (E.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ (by simp))⟩
  obtain ⟨hu,hul⟩ := strictTraceProduct_degree G.map G.degree_lt s
  obtain ⟨hv,hvl⟩ := strictTraceProduct_degree G.map G.degree_lt t
  rw [← hlen] at hv hvl
  have hGn : G.map.num≠0 := by intro hz; have hh := G.degree_lt; rw [hz,natDegree_zero] at hh; omega
  have hV : V≠0 := by
    intro hz
    change V.leadingCoeff=_ at hvl
    rw [hz,leadingCoeff_zero] at hvl
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hGn) hvl.symm
  have hval (hq : F.Q≠0) : U.coeff 0=V.coeff 0 ∧ V.coeff 0≠0 := by
    have hgq := hmode hq
    have hd0 : G.map.denom.coeff 0=0 := by rw [hGd,coeff_X_pow]; simp [Ne.symm hgq]
    have hn0 : G.map.num.coeff 0≠0 := by
      apply LowerEndpoint.ratFunc_num_constant_ne_zero G.map _ (Nat.pos_of_ne_zero hgq)
      intro z hz
      rw [hGd,roots_X_pow] at hz
      exact (by simpa using hz : G.Q≠0 ∧ z=0).2
    dsimp [U,V]
    rw [strictTraceProduct_coeff_zero _ hd0,strictTraceProduct_coeff_zero _ hd0,hlen]
    exact ⟨rfl,pow_ne_zero _ hn0⟩
  have hratio : algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V=x := by
    unfold U V x
    rw [strictTraceProduct_map,strictTraceProduct_map,hlen]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr G.map.denom_ne_zero))]
    rfl
  have hxE : x∈E := by
    rw [← hratio]
    apply strictTracePole_descent F.map hF F.degree_lt U V F.Q _ hFd F.degree_lt.le hu hv
      (hul.trans hvl.symm) hV hval E (IntermediateField.subset_adjoin _ _ (by simp)) δ
      (strictDerivationBy_adjoin_pair_closed F.map h hF) _ a
    · rwa [hratio]
    · intro y hy
      change (rationalDerivative F.map)⁻¹*rationalDerivative y=0 at hy
      have hz := (mul_eq_zero.mp hy).resolve_left (inv_ne_zero (strictRationalDerivative_nonzero F.map hF))
      obtain ⟨d,hc⟩ := strictRationalDerivation_constants y hz
      rw [hc]
      exact E.algebraMap_mem _
  have hG0 : G.map≠0 := fun hz=>hG ⟨0,by simp [hz]⟩
  have hrel : aeval G.map⁻¹ (strictReverseLogPolynomial s)=
      (algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V)*
        aeval G.map⁻¹ (strictReverseLogPolynomial t) := by
    rw [strictReverseLogPolynomial_eval _ hG0,strictReverseLogPolynomial_eval _ hG0,hratio,hlen]
    unfold x
    field_simp [strictLogValue_ne_zero G.map hG t]
  have hh := strictLocalProjection_actual F G hF hFd hGd hmode E
    (IntermediateField.subset_adjoin _ _ (by simp)) (strictReverseLogPolynomial s)
    (strictReverseLogPolynomial t) U V (hu.trans hv.symm) (hul.trans hvl.symm) hV
    (fun hz=>ho (by rw [hz]; exact dvd_zero _)) (by rwa [hratio]) hrel n ho
  have htop : IntermediateField.adjoin E {G.map⁻¹}=⊤ := by
    apply top_unique
    intro y _
    have hV : (IntermediateField.adjoin E {G.map⁻¹}).restrictScalars K=⊤ := by
      apply top_unique
      rw [←hgen]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact (IntermediateField.adjoin E {G.map⁻¹}).algebraMap_mem
          (⟨F.map,IntermediateField.subset_adjoin _ _ (by simp)⟩:E)
      · change G.map∈IntermediateField.adjoin E {G.map⁻¹}
        simpa only [inv_inv] using (IntermediateField.adjoin E {G.map⁻¹}).inv_mem
          (IntermediateField.subset_adjoin _ _ (by simp : G.map⁻¹∈({G.map⁻¹}:Set (RatFunc K))))
    have hy : y∈(IntermediateField.adjoin E {G.map⁻¹}).restrictScalars K := by rw [hV]; trivial
    exact hy
  let W := IntermediateField.adjoin K {F.map}
  let _ : FiniteDimensional W (RatFunc K) := strictTrace_finite F.map hF
  have hWE : W≤E := IntermediateField.adjoin_le_iff.mpr (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact IntermediateField.subset_adjoin _ _ (by simp))
  let _ := (IntermediateField.inclusion hWE).toAlgebra
  have : IsScalarTower W E (RatFunc K) := .of_algebraMap_eq' rfl
  have hi : IsIntegral E G.map⁻¹ := IsIntegral.tower_top (IsIntegral.of_finite W G.map⁻¹)
  have hf := IntermediateField.adjoin.finrank hi
  rw [htop,IntermediateField.finrank_top'] at hf
  exact hf.trans_le hh

/-- Actual absolute projection bound for a nonzero polynomial in the
logarithmic derivative over the early field. -/
theorem strictLocalLog_absolute_degree (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (h : RatFunc K) (c : K) (s t : List K) (hlen : s.length=t.length)
    (hd : strictDerivationBy F.map (strictLogValue G.map s/strictLogValue G.map t)=
      (algebraMap K (RatFunc K) c*h)*(strictLogValue G.map s/strictLogValue G.map t))
    (n : ℕ) (ho : ¬(X:K[X])^(n+1)∣strictReverseLogPolynomial s-strictReverseLogPolynomial t)
    (P : (IntermediateField.adjoin K {F.map})[X]) (hP : P≠0) (hz : aeval h P=0) :
    F.M≤P.natDegree*n := by
  let E := IntermediateField.adjoin K {F.map}
  let V := IntermediateField.adjoin E {h}
  let W := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
  have hVW : V.restrictScalars K=W := by
    unfold V W E
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,← IntermediateField.adjoin_union]
    simp only [Set.singleton_union]
  have hdim := strictLocalLog_degree F G hF hG hFd hGd hmode hgen h c s t hlen hd n ho
  change Module.finrank W (RatFunc K)≤_ at hdim
  rw [← hVW] at hdim
  have hi : IsIntegral E h := (show IsAlgebraic E h from ⟨P,hP,hz⟩).isIntegral
  have hf : Module.finrank E V≤P.natDegree := by
    rw [IntermediateField.adjoin.finrank hi]
    exact natDegree_le_of_dvd (minpoly.dvd E h hz) hP
  have ht := Module.finrank_mul_finrank E V (RatFunc K)
  rw [RatFunc.finrank_eq_max_natDegree] at ht
  change _=max F.M F.Q at ht
  rw [max_eq_left (show F.Q≤F.M from F.degree_lt.le)] at ht
  rw [←ht]
  exact Nat.mul_le_mul hf hdim

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictReverseLogPolynomial_eval
#print axioms Conjectures.Erdos.P931.strictLocalLog_degree

#print axioms Conjectures.Erdos.P931.strictLocalLog_absolute_degree
