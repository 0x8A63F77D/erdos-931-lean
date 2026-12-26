module
public import Erdos931.Geometry.Strict.StrictFactorBoxRank
public import Erdos931.Geometry.Strict.StrictEvenLinearRow

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictEvenBoxIndices (a d e : ℕ) : Finset (Fin 4×Fin 6) :=
  Finset.univ.filter fun i=>i.1.val≤d ∧ i.2.val≤a ∧ (i.1.val+i.2.val)%2=e

theorem strictEvenBox_injection (a d e : ℕ) (ha : a≤5) (hd : d≤3) :
    ∃ L : strictFactorBox (K:=K) a d e →ₗ[RatFunc K]
        (strictEvenBoxIndices a d e→RatFunc K),Function.Injective L := by
  let L : strictFactorBox (K:=K) a d e →ₗ[RatFunc K]
      (strictEvenBoxIndices a d e→RatFunc K) :=
    { toFun := fun p i=>(p.val.coeff i.val.1.val).coeff i.val.2.val
      map_add' := by intro p q; ext; simp
      map_smul' := by intro c p; ext; simp }
  refine ⟨L,?_⟩
  intro p q h
  apply Subtype.ext
  ext s v
  by_cases hs : s≤d ∧ v≤a ∧ (s+v)%2=e
  · let i : Fin 4×Fin 6 := (⟨s,by omega⟩,⟨v,by omega⟩)
    have hi : i∈strictEvenBoxIndices a d e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
    exact congrFun h ⟨i,hi⟩
  · exact (p.property s v hs).trans (q.property s v hs).symm

theorem strictEvenBox_finite (a d e : ℕ) (ha : a≤5) (hd : d≤3) :
    FiniteDimensional (RatFunc K) (strictFactorBox (K:=K) a d e) := by
  obtain ⟨L,hL⟩ := strictEvenBox_injection (K:=K) a d e ha hd
  exact FiniteDimensional.of_injective L hL

theorem strictEvenBox_rank (a d e : ℕ) (ha : a≤5) (hd : d≤3) :
    Module.finrank (RatFunc K) (strictFactorBox (K:=K) a d e)≤
      (strictEvenBoxIndices a d e).card := by
  obtain ⟨L,hL⟩ := strictEvenBox_injection (K:=K) a d e ha hd
  have hh := LinearMap.finrank_le_finrank_of_injective hL
  simpa [Module.finrank_fintype_fun_eq_card] using hh

/-- Exact finite parity count for the small quotient rectangle.
The only finite calculation here concerns 4×7 scalar positions. -/
theorem strictEvenBox_card (a d e : ℕ) (ha : a≤5) (hd : d≤3) (he : e≤1) :
    (strictEvenBoxIndices a d e).card≤((a+1)*(d+1)+1)/2 := by
  interval_cases a <;> interval_cases d <;> interval_cases e <;> decide


variable [CharZero K]
variable {n m : ℕ}
def strictRectTwistedLin (k : ℕ) : (StrictShiftIndex n m→RatFunc K)→ₗ[RatFunc K] StrictFactorRing K where
  toFun p := strictRectRow (fun i=>p i*algebraMap K[X] (RatFunc K)
    ((strictAPRootPoly k)^i.1.val))
  map_add' p q := by
    simp [strictRectRow,add_mul,map_add,Finset.sum_add_distrib]
  map_smul' c p := by
    simp [strictRectRow,smul_monomial,Finset.smul_sum,smul_eq_mul,mul_assoc]

omit [CharZero K] in
theorem strictRectTwistedLin_injective (k : ℕ) :
    Function.Injective (strictRectTwistedLin (K:=K) (n:=n) (m:=m) k) := by
  intro p q h
  funext i
  change strictRectRow (fun j=>p j*algebraMap K[X] (RatFunc K)
    (strictAPRootPoly k^j.1.val))=
    strictRectRow (fun j=>q j*algebraMap K[X] (RatFunc K)
    (strictAPRootPoly k^j.1.val)) at h
  have he := strictRectRow_injective (K:=K) h
  have hi := congrFun he i
  exact mul_right_cancel₀ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
      (pow_ne_zero _ (strictAPRootPoly_monic k).ne_zero)) hi

omit [CharZero K] in
theorem strictRectTwistedLin_actual (k : ℕ) (p : StrictShiftIndex n m→K[X]) :
    strictRectTwistedLin k (fun i=>algebraMap K[X] (RatFunc K) (p i))=
      strictRectTwistedRow k p := by
  change strictRectRow (fun i=>algebraMap K[X] (RatFunc K) (p i)*
      algebraMap K[X] (RatFunc K) (strictAPRootPoly k^i.1.val))=
    strictRectRow (fun i=>algebraMap K[X] (RatFunc K) (p i*strictAPRootPoly k^i.1.val))
  congr 1
  funext i
  rw [map_mul]


theorem strictEven_reflected_rank (k m : ℕ) (hm : m≤6) (_hmp : 0<m) (N : Submodule K (StrictShiftIndex 3 m→K[X]))
    (B : StrictFactorRing K) (hB : B≠0)
    (hdiv : ∀ p : N,B∣strictRectTwistedRow k p.val)
    (href : ∀ p : N,strictFactorReflect (strictRectTwistedRow k p.val)=strictRectTwistedRow k p.val)
    (e : ℕ) (he : e≤1) (hpar : strictFactorReflect B=C (C ((-1:RatFunc K)^e))*B)
    (ha : strictFactorYDegree B≤m-1) (hd : B.natDegree≤3) :
    Module.finrank (RatFunc K) (strictRows_ratSpan N)≤
      (((m-1-strictFactorYDegree B)+1)*((3-B.natDegree)+1)+1)/2 := by
  let a := m-1-strictFactorYDegree B
  let d := 3-B.natDegree
  let V := strictFactorBox (K:=K) a d e
  let S := strictRows_ratSpan N
  let T := strictRectTwistedLin (K:=K) (n:=3) (m:=m) k
  let L := LinearMap.mulLeft (RatFunc K) B
  let : FiniteDimensional (RatFunc K) V := strictEvenBox_finite a d e (by omega) (by omega)
  have hle : S.map T≤V.map L := by
    unfold S strictRows_ratSpan
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    change strictRectTwistedLin k (fun i=>algebraMap K[X] (RatFunc K) (p.val i))∈V.map L
    rw [strictRectTwistedLin_actual]
    obtain ⟨Q,hQ⟩ := hdiv p
    by_cases hQ0 : Q=0
    · rw [hQ,hQ0,mul_zero]
      exact Submodule.zero_mem _
    have hb := strictRectTwistedRow_degree k p.val
    have hb' := And.intro hb.2 hb.1
    rw [hQ,strictFactorYDegree_mul B Q hB hQ0,natDegree_mul hB hQ0] at hb'
    have hqp := strictReflectedFactor_quotient_parity B _ Q hB
      (href p) hQ ((-1:RatFunc K)^e)
      (by interval_cases e <;> simp) hpar
    have hQmem : Q∈V := strictFactorBox_mem Q a d e (by dsimp [a]; omega)
      (by dsimp [d]; omega) he hqp
    exact ⟨Q,hQmem,hQ.symm⟩
  let : FiniteDimensional (RatFunc K) (V.map L) := Module.Finite.map V L
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le L V
  have h3 := strictEvenBox_rank (K:=K) a d e (by omega) (by omega)
  have h4 := strictEvenBox_card a d e (by omega) (by omega) he
  have h5 := (Submodule.equivMapOfInjective T (strictRectTwistedLin_injective k) S).finrank_eq
  change Module.finrank (RatFunc K) S≤((a+1)*(d+1)+1)/2
  rw [h5]
  exact h1.trans (h2.trans (h3.trans h4))

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEvenBox_rank
#print axioms Conjectures.Erdos.P931.strictEvenBox_card
#print axioms Conjectures.Erdos.P931.strictRectTwistedLin_injective
#print axioms Conjectures.Erdos.P931.strictEven_reflected_rank
