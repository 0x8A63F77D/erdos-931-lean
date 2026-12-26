module
public import Erdos931.Geometry.Interior.StrictInteriorDifferenceLeading

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] {a : ℕ}

theorem strictFalling_eval_independent (d : Fin a→ℕ) (hd : Function.Injective d) :
    LinearIndependent K (fun j : Fin a=>fun i : Fin a=>
      (strictFallingPoly (K:=K) j.val).eval (d i:K)) := by
  let M : Matrix (Fin a) (Fin a) K :=
    Matrix.of fun i j => (strictFallingPoly (K:=K) j.val).eval (d i:K)
  have hM : M.det≠0 := by
    have he := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i=>(d i:K)) (fun j=>strictFallingPoly (K:=K) j.val)
      (fun j=>strictFallingPoly_degree j.val) (fun j=>strictFallingPoly_monic j.val)
    change (Matrix.vandermonde (fun i : Fin a=>(d i:K))).det=M.det at he
    rw [← he]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hd)
  exact Matrix.linearIndependent_cols_of_det_ne_zero hM

/-- True weighted differences are independent over K(X) when the
coordinate polynomials are nonzero and have different degrees. -/
theorem strictWeightedDifference_rows_independent (h : K) (hh : h≠0)
    (p : Fin a→K[X]) (hp : ∀ i,p i≠0)
    (hd : Function.Injective (fun i=>(p i).natDegree)) :
    LinearIndependent (RatFunc K) (fun j : Fin a=>fun i : Fin a=>
      algebraMap K[X] (RatFunc K) (strictWeightedDifference h j.val (p i))) := by
  let d (i : Fin a) := (p i).natDegree
  have hLI0 := strictFalling_eval_independent (K:=K) d hd
  apply strictRows_leading_independent _ d
  · exact fun j i=>strictWeightedDifference_degree h (p i) (d i) j.val le_rfl
  · rw [Fintype.linearIndependent_iff] at hLI0 ⊢
    intro w hw
    let b (j : Fin a) := w j*h^j.val
    have hzero : ∑ j,b j • (fun i : Fin a=>
        (strictFallingPoly (K:=K) j.val).eval (d i:K))=0 := by
      funext i
      have he := congrFun hw i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he ⊢
      have hh' : ∑ j,w j*(strictWeightedDifference h j.val (p i)).coeff (d i)=
          (p i).coeff (d i)*(∑ j,b j*(strictFallingPoly (K:=K) j.val).eval (d i:K)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [strictWeightedDifference_top h _ _ _ le_rfl]
        dsimp only [b]
        ring
      rw [hh'] at he
      have hn : (p i).coeff (d i)≠0 := by
        change (p i).coeff (p i).natDegree≠0
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (hp i)
      exact (mul_eq_zero.mp he).resolve_left hn
    intro j
    exact (mul_eq_zero.mp (hLI0 b hzero j)).resolve_right (pow_ne_zero _ hh)

/-- Actual stability plus one polynomial row of distinct degrees
forces full rational rank on these coordinates. -/
theorem strictStableRows_full (h : K) (hh : h≠0)
    (V : Submodule (RatFunc K) (Fin a→RatFunc K))
    (hstab : strictSigmaSpace (strictRatShiftEquiv h) V=V)
    (p : Fin a→K[X]) (hp : ∀ i,p i≠0)
    (hd : Function.Injective (fun i=>(p i).natDegree))
    (hm : (fun i=>algebraMap K[X] (RatFunc K) (p i))∈V) : V=⊤ := by
  let σ := strictRatShiftEquiv h
  let _ : RingHomSurjective (strictRatShiftEquiv h).toRingHom := ⟨σ.surjective⟩
  have hi (j : ℕ) : (fun i=>algebraMap K[X] (RatFunc K) ((strictDifference h)^[j] (p i)))∈V := by
    induction j with
    | zero => exact hm
    | succ j ih =>
      let row := fun i=>algebraMap K[X] (RatFunc K) ((strictDifference h)^[j] (p i))
      have hs : strictSigmaLinear σ row∈V := by
        rw [← hstab]
        exact Submodule.mem_map.mpr ⟨row,ih,rfl⟩
      have he : (fun i=>algebraMap K[X] (RatFunc K) ((strictDifference h)^[j+1] (p i)))=
          strictSigmaLinear σ row-row := by
        funext i
        rw [Function.iterate_succ_apply',strictDifference,map_sub]
        change algebraMap K[X] (RatFunc K) (taylor h ((strictDifference h)^[j] (p i)))-
          row i = strictRatShift h (row i)-row i
        rw [strictRatShift_poly]
      rw [he]
      exact V.sub_mem hs ih
  have hmem (j : Fin a) :
      (fun i=>algebraMap K[X] (RatFunc K) (strictWeightedDifference h j.val (p i)))∈V := by
    have hs := V.smul_mem (algebraMap K[X] (RatFunc K) (X^j.val)) (hi j.val)
    convert hs using 1
    funext i
    simp [strictWeightedDifference,map_mul]
  let q (j : Fin a) : V :=
    ⟨fun i=>algebraMap K[X] (RatFunc K) (strictWeightedDifference h j.val (p i)),hmem j⟩
  have hLI : LinearIndependent (RatFunc K) q :=
    LinearIndependent.of_comp V.subtype (strictWeightedDifference_rows_independent h hh p hp hd)
  have hdim := hLI.fintype_card_le_finrank
  apply Submodule.eq_top_of_finrank_eq
  have hle := Submodule.finrank_le V
  rw [Module.finrank_pi, Fintype.card_fin] at hle ⊢
  rw [Fintype.card_fin] at hdim
  exact le_antisymm hle hdim

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFalling_eval_independent
#print axioms Conjectures.Erdos.P931.strictWeightedDifference_rows_independent
#print axioms Conjectures.Erdos.P931.strictStableRows_full
