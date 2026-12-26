module
public import Erdos931.Geometry.Strict.StrictLocalProjectionDegree
public import Erdos931.Geometry.Strict.StrictTraceDescent

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K]

/-- Normalize an actual polynomial over K(t) to a primitive polynomial
over K[t], preserving its degree and divisibility into base-polynomial relations. -/
theorem strictPrimitiveNormalization (p : (RatFunc K)[X]) (hp : p≠0) :
    ∃ P : K[X][X],P.natDegree=p.natDegree ∧ P.IsPrimitive ∧
      ∀ Q : K[X][X], p∣Q.map (algebraMap K[X] (RatFunc K)) → P∣Q := by
  let : NormalizedGCDMonoid K[X] := Nonempty.some inferInstance
  let q := IsLocalization.integerNormalization (nonZeroDivisors K[X]) p
  let P := q.primPart
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  change q.map (algebraMap K[X] (RatFunc K))=_ at he
  have hcn : c≠0 := nonZeroDivisors.ne_zero hc
  have hmapcn : algebraMap K[X] (RatFunc K) c≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hcn
  have hqn : q≠0 := by
    intro hz
    rw [hz,Polynomial.map_zero] at he
    exact hp ((smul_eq_zero.mp he.symm).resolve_left hcn)
  have hd : q.natDegree=p.natDegree := by
    have hh := congrArg natDegree he
    rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K)] at hh
    rw [Algebra.smul_def] at hh
    change q.natDegree=(C (algebraMap K[X] (RatFunc K) c)*p).natDegree at hh
    rw [natDegree_C_mul hmapcn] at hh
    exact hh
  refine ⟨P,by rw [show P=q.primPart from rfl,natDegree_primPart,hd],q.isPrimitive_primPart,?_⟩
  intro Q hdiv
  apply q.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc K)
  have hPq : P∣q := ⟨C q.content, by rw [mul_comm]; exact q.eq_C_content_mul_primPart⟩
  have h1 := map_dvd (Polynomial.mapRingHom (algebraMap K[X] (RatFunc K))) hPq
  have h2 : q.map (algebraMap K[X] (RatFunc K))∣p := by
    rw [he,Algebra.smul_def]
    change C (algebraMap K[X] (RatFunc K) c)*p∣p
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hmapcn)).mul_left_dvd.mpr (dvd_refl _)
  exact h1.trans (h2.trans hdiv)

/-- A genuine intermediate-field minimal polynomial of reciprocal G
divides both mapped relations; the local polynomial factor argument gives
a bound on its actual degree over that intermediate field. -/
theorem strictLocalProjection_minpoly (E : IntermediateField K (RatFunc K))
    (x : RatFunc K) (P Q : K[X][X]) (hP : P≠0) (hQ : Q≠0)
    (_hPz : (P.map (algebraMap K[X] (RatFunc K))).eval x=0)
    (_hQz : (Q.map (algebraMap K[X] (RatFunc K))).eval x=0)
    (U V : E[X]) (hU : U≠0) (_hV : V≠0) (hUz : aeval x U=0) (hVz : aeval x V=0)
    (heU : U.map (algebraMap E (RatFunc K))∣P.map (algebraMap K[X] (RatFunc K)))
    (heV : V.map (algebraMap E (RatFunc K))∣Q.map (algebraMap K[X] (RatFunc K)))
    (c : K) (hc : c≠0) (hspec : strictBaseLeading P=C c*X^P.natDegree)
    (n : ℕ) (horder : ¬(X:K[X])^(n+1)∣strictBaseLeading Q) :
    (minpoly E x).natDegree≤n := by
  let p := (minpoly E x).map (algebraMap E (RatFunc K))
  have hi : IsIntegral E x := (show IsAlgebraic E x from ⟨U,hU,hUz⟩).isIntegral
  have hpn : p≠0 := (Polynomial.map_ne_zero_iff (algebraMap E (RatFunc K)).injective).mpr (minpoly.ne_zero hi)
  obtain ⟨A,hAd,_,hdiv⟩ := strictPrimitiveNormalization p hpn
  have h1 := hdiv P ((map_dvd (Polynomial.mapRingHom (algebraMap E (RatFunc K))) (minpoly.dvd E x hUz)).trans heU)
  have h2 := hdiv Q ((map_dvd (Polynomial.mapRingHom (algebraMap E (RatFunc K))) (minpoly.dvd E x hVz)).trans heV)
  have hh := strictLocalProjection_bound A P Q hP hQ h1 h2 c hc hspec n horder
  rw [hAd,natDegree_map_eq_of_injective (algebraMap E (RatFunc K)).injective] at hh
  exact hh

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictPrimitiveNormalization
#print axioms Conjectures.Erdos.P931.strictLocalProjection_minpoly
