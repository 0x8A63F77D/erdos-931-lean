module
public import Conjectures.Erdos.P931.StrictLateFourResultant
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {E L : Type*} [Field E] [Field L]

theorem strictLateFour_swap_coeff (P : E[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j=(P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : i=m <;> by_cases hj : j=n <;> simp [hi,hj]

theorem strictLateFour_coeffBound_iff (P : E[X][X]) (m : ℕ) :
    (∀ i,(P.coeff i).natDegree≤m) ↔ (Bivariate.swap P).natDegree≤m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i hi
    ext j
    rw [strictLateFour_swap_coeff,coeff_zero]
    exact h j i hi
  · intro h i j hj
    rw [← strictLateFour_swap_coeff]
    rw [h j hj,coeff_zero]

theorem strictLateFour_factor_bounds (P Q : E[X][X]) (hQ : Q≠0)
    (hdiv : P∣Q) (m n : ℕ) (hQm : ∀ i,(Q.coeff i).natDegree≤m)
    (hQn : Q.natDegree≤n) :
    (∀ i,(P.coeff i).natDegree≤m) ∧ P.natDegree≤n := by
  refine ⟨(strictLateFour_coeffBound_iff _ _).mpr ?_,(natDegree_le_of_dvd hdiv hQ).trans hQn⟩
  have hswap : Bivariate.swap Q≠0 := by
    intro h
    exact hQ (Bivariate.swap.injective (h.trans (map_zero Bivariate.swap).symm))
  apply (natDegree_le_of_dvd (map_dvd Bivariate.swap hdiv) hswap).trans
  exact (strictLateFour_coeffBound_iff _ _).mp hQm

/-- An actual vanishing nonzero polynomial has an irreducible divisor
that vanishes, not merely a factor of its formal reflection. -/
theorem strictLateFour_actual_irreducible (φ : E[X][X]→+*L)
    (P : E[X][X]) (hP : P≠0) (hz : φ P=0) :
    ∃ C : E[X][X],Irreducible C ∧ C∣P ∧ φ C=0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hP rfl).elim
  | h₂ x hx => exact ((hx.map φ).ne_zero hz).elim
  | h₃ a p ha hp ih =>
    rw [map_mul,mul_eq_zero] at hz
    rcases hz with hpz|haz
    · exact ⟨p,hp.irreducible,dvd_mul_right _ _,hpz⟩
    · obtain ⟨c,hc,hd,hz⟩ := ih ha haz
      exact ⟨c,hc,dvd_mul_of_dvd_right hd _,hz⟩

/-- A mixed actual irreducible factor of a six-by-three row divides
every other actual vanishing row.  The degree-zero-in-Z case is
excluded already by the degree-36 hypothesis. -/
theorem strictLateFour_common_irreducible
    (φ : E[X]→+*L) (r : L)
    (hsmall : ∀ p : E[X],p≠0 → p.natDegree≤36 → φ p≠0)
    (P : E[X][X]) (hP : P≠0) (hp : P.natDegree≤6)
    (hp' : ∀ i,(P.coeff i).natDegree≤3) (hzP : (P.map φ).eval r=0) :
    ∃ A : E[X][X],Irreducible A ∧ 0<A.natDegree ∧ A.natDegree≤6 ∧
      (∀ i,(A.coeff i).natDegree≤3) ∧ (A.map φ).eval r=0 ∧
      ∀ Q : E[X][X], Q.natDegree≤6 → (∀ i,(Q.coeff i).natDegree≤3) →
        (Q.map φ).eval r=0 → A∣Q := by
  let ev : E[X][X]→+*L := Polynomial.eval₂RingHom φ r
  obtain ⟨A,hA,hdiv,hz⟩ := strictLateFour_actual_irreducible ev P hP (by simpa [ev,eval_map] using hzP)
  have hAz : (A.map φ).eval r=0 := by simpa [ev,eval_map] using hz
  obtain ⟨hc,hd⟩ := strictLateFour_factor_bounds A P hP hdiv 3 6 hp' hp
  have hpos : 0<A.natDegree := by
    by_contra! hn
    have he : A=C (A.coeff 0) := eq_C_of_natDegree_le_zero hn
    have hne : A.coeff 0≠0 := by intro h; exact hA.ne_zero (by rw [he,h,C_0])
    have h := hsmall _ hne ((hc 0).trans (by decide))
    exact h (by rw [he,map_C,eval_C] at hAz; exact hAz)
  have hprim : A.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro a ha
    obtain ⟨b,hb⟩ := ha
    rcases hA.isUnit_or_isUnit hb with hu|hu
    · exact isUnit_C.mp hu
    · have he := natDegree_mul (show C a≠0 from fun h => hA.ne_zero (hb.trans (by rw [h,zero_mul]))) hu.ne_zero
      rw [← hb,natDegree_C,natDegree_eq_zero_of_isUnit hu,add_zero] at he
      omega
  have hAi : Irreducible (A.map (algebraMap E[X] (RatFunc E))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hA
  refine ⟨A,hA,hpos,hd,hc,hAz,?_⟩
  intro Q hQ hQ' hQz
  by_cases hzero : Q=0
  · simp [hzero]
  have hnc := strictLateFour_resultant_not_coprime φ r hsmall A Q hA.ne_zero hzero hd hQ hc hQ' hAz hQz
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc E)
  by_contra hnd
  exact hnc (hAi.coprime_iff_not_dvd.mpr hnd)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFour_swap_coeff
#print axioms Conjectures.Erdos.P931.strictLateFour_coeffBound_iff
#print axioms Conjectures.Erdos.P931.strictLateFour_factor_bounds
#print axioms Conjectures.Erdos.P931.strictLateFour_actual_irreducible
#print axioms Conjectures.Erdos.P931.strictLateFour_common_irreducible
