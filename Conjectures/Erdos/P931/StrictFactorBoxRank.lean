module
public import Conjectures.Erdos.P931.StrictLateFourUpperFiltration

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Coefficient support of a quotient in a rectangular bidegree box
and one fixed total parity. -/
def strictFactorBox (a d e : ℕ) : Submodule (RatFunc K) (StrictFactorRing K) where
  carrier := {P | ∀ s v,¬(s≤d ∧ v≤a ∧ (s+v)%2=e)→(P.coeff s).coeff v=0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq s v h
    simp [hp s v h,hq s v h]
  smul_mem' := by
    intro c p hp s v h
    simp [hp s v h]

def strictFactorBoxIndices (a d e : ℕ) : Finset (Fin 7×Fin 4) :=
  Finset.univ.filter fun i=>i.1.val≤d ∧ i.2.val≤a ∧ (i.1.val+i.2.val)%2=e

theorem strictFactorBox_injection (a d e : ℕ) (ha : a≤3) (hd : d≤6) :
    ∃ L : strictFactorBox (K:=K) a d e →ₗ[RatFunc K]
        (strictFactorBoxIndices a d e→RatFunc K),Function.Injective L := by
  let L : strictFactorBox (K:=K) a d e →ₗ[RatFunc K]
      (strictFactorBoxIndices a d e→RatFunc K) :=
    { toFun := fun p i=>(p.val.coeff i.val.1.val).coeff i.val.2.val
      map_add' := by intro p q; ext; simp
      map_smul' := by intro c p; ext; simp }
  refine ⟨L,?_⟩
  intro p q h
  apply Subtype.ext
  ext s v
  by_cases hs : s≤d ∧ v≤a ∧ (s+v)%2=e
  · let i : Fin 7×Fin 4 := (⟨s,by omega⟩,⟨v,by omega⟩)
    have hi : i∈strictFactorBoxIndices a d e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
    exact congrFun h ⟨i,hi⟩
  · exact (p.property s v hs).trans (q.property s v hs).symm

theorem strictFactorBox_finite (a d e : ℕ) (ha : a≤3) (hd : d≤6) :
    FiniteDimensional (RatFunc K) (strictFactorBox (K:=K) a d e) := by
  obtain ⟨L,hL⟩ := strictFactorBox_injection (K:=K) a d e ha hd
  exact FiniteDimensional.of_injective L hL

theorem strictFactorBox_rank (a d e : ℕ) (ha : a≤3) (hd : d≤6) :
    Module.finrank (RatFunc K) (strictFactorBox (K:=K) a d e)≤
      (strictFactorBoxIndices a d e).card := by
  obtain ⟨L,hL⟩ := strictFactorBox_injection (K:=K) a d e ha hd
  have hh := LinearMap.finrank_le_finrank_of_injective hL
  simpa [Module.finrank_fintype_fun_eq_card] using hh

/-- Exact finite parity count for the small quotient rectangle.
The only finite calculation here concerns 4×7 scalar positions. -/
theorem strictFactorBox_card (a d e : ℕ) (ha : a≤3) (hd : d≤6) (he : e≤1) :
    (strictFactorBoxIndices a d e).card≤((a+1)*(d+1)+1)/2 := by
  interval_cases a <;> interval_cases d <;> interval_cases e <;> decide

variable [CharZero K]

/-- Actual bounded, definite-parity quotient lies in its exact
coefficient box. -/
theorem strictFactorBox_mem (P : StrictFactorRing K) (a d e : ℕ)
    (ha : strictFactorYDegree P≤a) (hd : P.natDegree≤d)
    (he : e≤1) (hp : strictFactorReflect P=C (C ((-1:RatFunc K)^e))*P) :
    P∈strictFactorBox (K:=K) a d e := by
  intro s v hn
  by_cases hs : s≤d
  · by_cases hv : v≤a
    · have hpar : (s+v)%2≠e := by omega
      have hcoeff := congrArg (fun Q : StrictFactorRing K=>(Q.coeff s).coeff v) hp
      rw [strictFactorReflect_coeff,coeff_C_mul,coeff_C_mul,←pow_add] at hcoeff
      have hsign : (-1:RatFunc K)^(s+v)≠(-1:RatFunc K)^e := by
        intro h
        have hne : (-1:RatFunc K)≠1 := by norm_num
        interval_cases e
        · rw [pow_zero,neg_one_pow_eq_one_iff_even hne,Nat.even_iff] at h
          omega
        · rw [pow_one,neg_one_pow_eq_neg_one_iff_odd hne,Nat.odd_iff] at h
          omega
      by_contra! hne
      exact hsign (mul_right_cancel₀ hne hcoeff)
    · have hv' : a<v := by omega
      exact (natDegree_le_iff_coeff_eq_zero.mp ((strictFactorYDegree_le_iff P a).mp ha s)) v hv'
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by omega)),coeff_zero]

/-- Scalar extension of the actual fourteen-coordinate row, still
using the exact H^s multipliers. -/
def strictLateFourTwistedLin (k : ℕ) : (Fin 14→RatFunc K)→ₗ[RatFunc K] StrictFactorRing K where
  toFun p := strictLateFourRow (fun i=>p i*algebraMap K[X] (RatFunc K)
    ((strictAPRootPoly k)^strictLateFourS i))
  map_add' p q := by
    simp [strictLateFourRow,add_mul,map_add,Finset.sum_add_distrib]
  map_smul' c p := by
    simp [strictLateFourRow,smul_monomial,Finset.smul_sum,smul_eq_mul,mul_assoc]

omit [CharZero K] in
theorem strictLateFourTwistedLin_injective (k : ℕ) :
    Function.Injective (strictLateFourTwistedLin (K:=K) k) := by
  intro p q h
  funext i
  change strictLateFourRow (fun j=>p j*algebraMap K[X] (RatFunc K)
    (strictAPRootPoly k^strictLateFourS j))=
    strictLateFourRow (fun j=>q j*algebraMap K[X] (RatFunc K)
    (strictAPRootPoly k^strictLateFourS j)) at h
  have he := strictLateFourRow_injective (E:=RatFunc K) h
  have hi := congrFun he i
  exact mul_right_cancel₀ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
      (pow_ne_zero _ (strictAPRootPoly_monic k).ne_zero)) hi

omit [CharZero K] in
theorem strictLateFourTwistedLin_actual (k : ℕ) (p : Fin 14→K[X]) :
    strictLateFourTwistedLin k (fun i=>algebraMap K[X] (RatFunc K) (p i))=
      strictLateFourTwistedFactorRow k p := by
  change strictLateFourRow (fun i=>algebraMap K[X] (RatFunc K) (p i)*
      algebraMap K[X] (RatFunc K) (strictAPRootPoly k^strictLateFourS i))=
    strictLateFourRow (fun i=>algebraMap K[X] (RatFunc K) (p i*strictAPRootPoly k^strictLateFourS i))
  congr 1
  funext i
  rw [map_mul]

/-- Actual expanded rational rank bound from a nonzero reflected
factor dividing all rows, with its verified parity and bidegree. -/
theorem strictLateFour_reflected_rank (k : ℕ) (N : Submodule K (Fin 14→K[X]))
    (B : StrictFactorRing K) (hB : B≠0)
    (hdiv : ∀ p : N,B∣strictLateFourTwistedFactorRow k p.val)
    (e : ℕ) (he : e≤1) (hpar : strictFactorReflect B=C (C ((-1:RatFunc K)^e))*B)
    (ha : strictFactorYDegree B≤3) (hd : B.natDegree≤6) :
    Module.finrank (RatFunc K) (strictRows_ratSpan N)≤
      (((3-strictFactorYDegree B)+1)*((6-B.natDegree)+1)+1)/2 := by
  let a := 3-strictFactorYDegree B
  let d := 6-B.natDegree
  let V := strictFactorBox (K:=K) a d e
  let S := strictRows_ratSpan N
  let T := strictLateFourTwistedLin (K:=K) k
  let L := LinearMap.mulLeft (RatFunc K) B
  let : FiniteDimensional (RatFunc K) V := strictFactorBox_finite a d e (by omega) (by omega)
  have hle : S.map T≤V.map L := by
    unfold S strictRows_ratSpan
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    change strictLateFourTwistedLin k (fun i=>algebraMap K[X] (RatFunc K) (p.val i))∈V.map L
    rw [strictLateFourTwistedLin_actual]
    obtain ⟨Q,hQ⟩ := hdiv p
    by_cases hQ0 : Q=0
    · rw [hQ,hQ0,mul_zero]
      exact Submodule.zero_mem _
    have hb := strictLateFourTwistedFactorRow_bidegree k p.val
    rw [hQ,strictFactorYDegree_mul B Q hB hQ0,natDegree_mul hB hQ0] at hb
    have hqp := strictReflectedFactor_quotient_parity B _ Q hB
      (strictLateFourTwistedFactorRow_reflect k p.val) hQ ((-1:RatFunc K)^e)
      (by interval_cases e <;> simp) hpar
    have hQmem : Q∈V := strictFactorBox_mem Q a d e (by dsimp [a]; omega)
      (by dsimp [d]; omega) he hqp
    exact ⟨Q,hQmem,hQ.symm⟩
  let : FiniteDimensional (RatFunc K) (V.map L) := Module.Finite.map V L
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le L V
  have h3 := strictFactorBox_rank (K:=K) a d e (by omega) (by omega)
  have h4 := strictFactorBox_card a d e (by omega) (by omega) he
  have h5 := (Submodule.equivMapOfInjective T (strictLateFourTwistedLin_injective k) S).finrank_eq
  change Module.finrank (RatFunc K) S≤((a+1)*(d+1)+1)/2
  rw [h5]
  exact h1.trans (h2.trans (h3.trans h4))

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactorBox_injection
#print axioms Conjectures.Erdos.P931.strictFactorBox_finite
#print axioms Conjectures.Erdos.P931.strictFactorBox_rank
#print axioms Conjectures.Erdos.P931.strictFactorBox_card
#print axioms Conjectures.Erdos.P931.strictFactorBox_mem
#print axioms Conjectures.Erdos.P931.strictLateFourTwistedLin_injective
#print axioms Conjectures.Erdos.P931.strictLateFourTwistedLin_actual
#print axioms Conjectures.Erdos.P931.strictLateFour_reflected_rank
