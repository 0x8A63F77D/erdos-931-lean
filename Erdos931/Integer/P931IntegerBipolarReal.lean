module
public import Erdos931.Integer.P931IntegerBipolarInverseImage
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open scoped BigOperators

def integerBipolar_realSquares (l : ℕ) : Finset ℝ :=
  (integerBipolar_realGrid l).image (fun v=>v^2)

theorem integerBipolar_realGrid_card (k : ℕ) (hk : 1≤k) :
    (integerBipolar_realGrid k).card=k := by
  have h := congrArg Finset.card (integerBipolar_realGrid_cast k hk)
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective,comparableCenterGrid_card] at h
  exact h

theorem integerBipolar_realSquares_cast (l : ℕ) (hl : 1≤l) :
    (integerBipolar_realSquares l).image (fun x:ℝ=>(x:ℂ))=
      (comparableCenterGrid l).image (fun x:ℂ=>x^2) := by
  rw [← integerBipolar_realGrid_cast l hl,integerBipolar_realSquares,
    Finset.image_image,Finset.image_image]
  simp only [Function.comp_def,Complex.ofReal_pow]

/-- The actual strict range k>2d and real grid values give genuine
real coefficients via polynomial interpolation, and every target
level polynomial splits over the reals. -/
theorem integerBipolar_real_descent
    (P : ℂ[X]) (k l d : ℕ) (hk : 1≤k) (hl : 1≤l) (hd : 0<d)
    (hsize : 2*d<k) (hP : P.natDegree=2*d)
    (hI : ∀ z:ℂ,z∈comparableCenterGrid k ↔
      P.eval z∈(comparableCenterGrid l).image (fun w=>w^2)) :
    ∃ Q : ℝ[X], Q.natDegree=2*d ∧ Q.map (algebraMap ℝ ℂ)=P ∧
      (∀ z:ℝ,z∈integerBipolar_realGrid k ↔ Q.eval z∈integerBipolar_realSquares l) ∧
      ∀ y∈integerBipolar_realSquares l,(Q-C y).Splits := by
  classical
  let S := integerBipolar_realGrid k
  let v : ℝ→ℝ := fun u=>(P.eval (u:ℂ)).re
  let Q := Lagrange.interpolate S id v
  have hdQ : Q.degree<S.card := Lagrange.degree_interpolate_lt v (Set.injOn_id _)
  have hS : S.card=k := integerBipolar_realGrid_card k hk
  have hDP : P.degree<S.card := by
    rw [hS]
    exact degree_le_natDegree.trans_lt (by rw [hP]; exact_mod_cast hsize)
  have hmap : Q.map (algebraMap ℝ ℂ)=P := by
    apply eq_of_degrees_lt_of_eval_index_eq S (fun _ _ _ _ e=>Complex.ofReal_injective e)
      (degree_map_le.trans_lt hdQ) hDP
    intro u hu
    have huC : (u:ℂ)∈comparableCenterGrid k := by
      rw [← integerBipolar_realGrid_cast k hk]
      exact Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have hv := (hI (u:ℂ)).mp huC
    rw [← integerBipolar_realSquares_cast l hl] at hv
    obtain ⟨t,ht,hte⟩ := Finset.mem_image.mp hv
    have hEval : Q.eval u=v u := Lagrange.eval_interpolate_at_node v (Set.injOn_id _) hu
    rw [← show (algebraMap ℝ ℂ) u=(u:ℂ) from rfl,eval_map_apply,hEval]
    change ((P.eval (u:ℂ)).re:ℂ)=P.eval (u:ℂ)
    rw [← hte,Complex.ofReal_re]
  have hQdeg : Q.natDegree=2*d := by
    rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ),hmap,hP]
  have hQeval (z : ℝ) : ((Q.eval z:ℝ):ℂ)=P.eval (z:ℂ) := by
    rw [← hmap,← show (algebraMap ℝ ℂ) z=(z:ℂ) from rfl,eval_map_apply]
    rfl
  have hEq (z : ℝ) : z∈integerBipolar_realGrid k ↔ Q.eval z∈integerBipolar_realSquares l := by
    have h := hI (z:ℂ)
    rw [← integerBipolar_realGrid_cast k hk,← integerBipolar_realSquares_cast l hl,← hQeval] at h
    simpa [Finset.mem_image] using h
  refine ⟨Q,hQdeg,hmap,hEq,?_⟩
  intro y hy
  apply Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro z hz
  rw [Polynomial.map_sub,Polynomial.map_C,hmap] at hz
  have hpne : P-C (y:ℂ)≠0 := by
    intro hh
    have he := congrArg natDegree hh
    rw [natDegree_sub_C,hP,natDegree_zero] at he
    omega
  have hroot : P.eval z=(y:ℂ) := by simpa [IsRoot,sub_eq_zero] using (mem_roots hpne).mp hz
  have hzmem : z∈comparableCenterGrid k := by
    apply (hI z).mpr
    rw [hroot,← integerBipolar_realSquares_cast l hl]
    exact Finset.mem_image.mpr ⟨y,hy,rfl⟩
  rw [← integerBipolar_realGrid_cast k hk] at hzmem
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hzmem
  exact ⟨u,rfl⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.integerBipolar_realGrid_card
#print axioms P931.UpstreamCurve.integerBipolar_realSquares_cast
#print axioms P931.UpstreamCurve.integerBipolar_real_descent
