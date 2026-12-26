module
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Pi

/-!
# Leading-row rank under coordinatewise degree filtration
Actual polynomial rows with differing degree caps are embedded into the
rational function field. The rank of the top coefficient map cannot
exceed the rational row rank: clear denominators, then read the largest
degree of any polynomial coefficient in the dependence.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {ι κ : Type*}

/-- A finite family of genuine rational functions has a nonzero common
denominator, with each cleared numerator a polynomial. -/
theorem strictRows_clearDenominator [Fintype ι] (a : ι → RatFunc K) :
    ∃ Q : K[X], Q≠0 ∧ ∃ b : ι → K[X],
      ∀ i,algebraMap K[X] (RatFunc K) (b i)=
        algebraMap K[X] (RatFunc K) Q * a i := by
  classical
  let Q := ∏ i, (a i).denom
  let b (i : ι) := (∏ j∈Finset.univ.erase i,(a j).denom)*(a i).num
  refine ⟨Q,Finset.prod_ne_zero_iff.mpr (fun i _=> (a i).denom_ne_zero),b,?_⟩
  intro i
  have hQ : Q=(∏ j∈Finset.univ.erase i,(a j).denom)*(a i).denom :=
    (Finset.prod_erase_mul Finset.univ (fun j => (a j).denom) (Finset.mem_univ i)).symm
  rw [hQ]; dsimp only [b]
  rw [map_mul,map_mul,mul_assoc]
  have he := (div_eq_iff (RatFunc.algebraMap_ne_zero (a i).denom_ne_zero)).mp
    (RatFunc.num_div_denom (a i))
  rw [mul_comm (a i) _] at he
  rw [← he]

/-- Independence of the prescribed top coefficient rows entails
independence over the actual rational function field. -/
theorem strictRows_leading_independent [Fintype ι]
    (p : ι → κ → K[X]) (d : κ → ℕ)
    (hp : ∀ i j,(p i j).natDegree≤d j)
    (h : LinearIndependent K (fun i j => (p i j).coeff (d j))) :
    LinearIndependent (RatFunc K) (fun i j=>algebraMap K[X] (RatFunc K) (p i j)) := by
  classical
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  obtain ⟨Q,hQ,b,hb⟩ := strictRows_clearDenominator a
  have hb0 : ∀ j,∑ i, b i*p i j=0 := by
    intro j
    apply RatFunc.algebraMap_injective (K:=K)
    rw [map_sum,map_zero]
    simp only [map_mul,hb,mul_assoc,← Finset.mul_sum]
    have he := congrFun ha j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at he
    rw [he,mul_zero]
  let D := Finset.univ.sup (fun i=>(b i).natDegree)
  have hD (i : ι) : (b i).natDegree≤D := Finset.le_sup (f:=fun j => (b j).natDegree) (Finset.mem_univ i)
  have hcoeff : ∑ i,(b i).coeff D • (fun j=>(p i j).coeff (d j))=0 := by
    funext j
    have he := congrArg (fun f : K[X]=>f.coeff (D+d j)) (hb0 j)
    rw [finsetSum_coeff,coeff_zero] at he
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      coeff_mul_add_eq_of_natDegree_le (hD _) (hp _ j)] using he
  have hzero := h (fun i=>(b i).coeff D) hcoeff
  have hbnz : ∀ i,b i=0 := by
    intro i'
    by_contra hn
    let _ : Nonempty ι := ⟨i'⟩
    obtain ⟨j,hj,he⟩ := Finset.sup_mem_of_nonempty (f:=fun i=>(b i).natDegree)
        (Finset.univ_nonempty (α:=ι))
    have hbj : b j≠0 := by
      intro hz
      have hd : D=0 := by
        change (b j).natDegree=D at he
        rw [hz,natDegree_zero] at he
        exact he.symm
      have hbi : (b i').natDegree=D := by have := hD i'; omega
      have hc := hzero i'
      rw [← hbi,coeff_natDegree,leadingCoeff_eq_zero] at hc
      exact hn hc
    have hz := hzero j
    change (b j).natDegree=D at he
    rw [← he,coeff_natDegree,leadingCoeff_eq_zero] at hz
    exact hbj hz
  have hi := hb i
  rw [hbnz i,map_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (RatFunc.algebraMap_ne_zero hQ)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_clearDenominator
#print axioms Conjectures.Erdos.P931.strictRows_leading_independent
