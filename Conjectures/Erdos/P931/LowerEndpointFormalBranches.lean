module
public import Conjectures.Erdos.P931.LowerEndpointFibreDiscriminant
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- A simple root of the coefficientwise reduction of a monic
power-series polynomial lifts to an actual power-series root. -/
theorem simple_powerSeries_root_lifts
    (p : (PowerSeries K)[X]) (hp : p.Monic) (a : K)
    (ha : (p.map PowerSeries.constantCoeff).IsRoot a)
    (hd : (p.map PowerSeries.constantCoeff).derivative.eval a≠0) :
    ∃ α : PowerSeries K,p.IsRoot α ∧ PowerSeries.constantCoeff α=a := by
  let R := PowerSeries K
  let I : Ideal R := Ideal.span {(PowerSeries.X : R)}
  have he : p.eval (PowerSeries.C a) ∈ I := by
    dsimp only [I]
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    have h := eval_map_apply (f:=PowerSeries.constantCoeff (R:=K)) (p:=p) (PowerSeries.C a)
    rw [PowerSeries.constantCoeff_C] at h
    exact h.symm.trans ha
  have hunit : IsUnit (p.derivative.eval (PowerSeries.C a)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    have h := eval_map_apply (f:=PowerSeries.constantCoeff (R:=K)) (p:=p.derivative) (PowerSeries.C a)
    rw [PowerSeries.constantCoeff_C,← derivative_map] at h
    rw [← h]
    exact hd
  obtain ⟨α,hα,hsub⟩ :=
    HenselianRing.is_henselian (R:=R) (I:=I) p hp (PowerSeries.C a) he
      (hunit.map (Ideal.Quotient.mk I))
  refine ⟨α,hα,?_⟩
  dsimp only [I] at hsub
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] at hsub
  exact hsub

/-- Every simple root of G(T)-y extends to a branch of G(T)=y+u
over K[[u]], even when the polynomial is not monic. -/
theorem simple_fibre_root_lifts (g : K[X]) (y a : K)
    (hg : 0<g.natDegree) (ha : g.eval a=y) (hd : g.derivative.eval a≠0) :
    ∃ α : PowerSeries K,PowerSeries.constantCoeff α=a ∧
      (g.map (PowerSeries.C : K→+*PowerSeries K)).eval α=PowerSeries.C y+PowerSeries.X := by
  let c := g.leadingCoeff
  have hc : c≠0 := leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hg; omega)
  let q : (PowerSeries K)[X] :=
    g.map PowerSeries.C-C (PowerSeries.C y+PowerSeries.X)
  let p := C (PowerSeries.C c⁻¹)*q
  have hqdeg : q.natDegree=g.natDegree := by simp only [q,natDegree_sub_C,natDegree_map_eq_of_injective PowerSeries.C_injective]
  have hqlc : q.leadingCoeff=PowerSeries.C c := by
    dsimp only [q,c]
    rw [leadingCoeff_sub_of_degree_lt]
    · exact leadingCoeff_map_of_injective PowerSeries.C_injective _
    · apply lt_of_le_of_lt degree_C_le
      exact natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_map_eq_of_injective PowerSeries.C_injective])
  have hp : p.Monic := by
    change (C (PowerSeries.C c⁻¹)*q).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,hqlc,← map_mul,inv_mul_cancel₀ hc,map_one]
  have hmap : p.map (PowerSeries.constantCoeff (R:=K))= C c⁻¹*(g-C y) := by
    simp [p,q,map_map,show (PowerSeries.constantCoeff (R:=K)).comp PowerSeries.C=RingHom.id K by ext; simp]
  have hroot : (p.map PowerSeries.constantCoeff).IsRoot a := by
    rw [hmap]
    simp [IsRoot,ha]
  have hder : (p.map PowerSeries.constantCoeff).derivative.eval a≠0 := by
    rw [hmap,derivative_C_mul,derivative_sub,derivative_C,sub_zero,eval_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero hc) hd
  obtain ⟨α,hα,hαconst⟩ := simple_powerSeries_root_lifts p hp a hroot hder
  refine ⟨α,hαconst,?_⟩
  change (C (PowerSeries.C c⁻¹)*q).eval α=0 at hα
  rw [eval_mul,eval_C] at hα
  have hc' : PowerSeries.C c⁻¹≠0 := by
    simpa only [map_zero] using PowerSeries.C_injective.ne (inv_ne_zero hc)
  have hq := (mul_eq_zero.mp hα).resolve_left hc'
  change (g.map PowerSeries.C-C (PowerSeries.C y+PowerSeries.X)).eval α=0 at hq
  rw [eval_sub,eval_C,sub_eq_zero] at hq
  exact hq

/-- For an actual branch reducing to a, the elementary local order
statement needs no analytical convergence or inverse-function estimate. -/
theorem fibre_branch_multiplicity_dvd
    (f : K[X]) (a v : K) (α : PowerSeries K)
    (hα : PowerSeries.constantCoeff α=a) :
    PowerSeries.X^(rootMultiplicity a (f-C v)) ∣
      (f.map PowerSeries.C).eval α-PowerSeries.C v := by
  obtain ⟨q,hq⟩ := pow_rootMultiplicity_dvd (f-C v) a
  have he : (PowerSeries.X : PowerSeries K)∣α-PowerSeries.C a := by
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,hα,sub_self]
  have hm : (f.map PowerSeries.C).eval α-PowerSeries.C v =
      (α-PowerSeries.C a)^(rootMultiplicity a (f-C v))*(q.map PowerSeries.C).eval α := by
    have h := congrArg (fun p : K[X] => (p.map PowerSeries.C).eval α) hq
    simpa only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,eval_mul,eval_sub,eval_C,eval_X,eval_pow] using h
  rw [hm]
  exact (pow_dvd_pow_of_dvd he _).trans (dvd_mul_right _ _)

/-- A pair of branches over the same early and late labels contributes
at least min(e,e') to the vanishing order of the discriminant. -/
theorem fibre_branch_pair_dvd (f : K[X]) (a b v : K) (α β : PowerSeries K)
    (hα : PowerSeries.constantCoeff α=a) (hβ : PowerSeries.constantCoeff β=b) :
    PowerSeries.X^(min (rootMultiplicity a (f-C v)) (rootMultiplicity b (f-C v))) ∣
        (f.map PowerSeries.C).eval α-(f.map PowerSeries.C).eval β := by
  have h1 := fibre_branch_multiplicity_dvd f a v α hα
  have h2 := fibre_branch_multiplicity_dvd f b v β hβ
  have h1' := (pow_dvd_pow (PowerSeries.X : PowerSeries K) (min_le_left (rootMultiplicity a (f-C v)) (rootMultiplicity b (f-C v)))).trans h1
  have h2' := (pow_dvd_pow (PowerSeries.X : PowerSeries K) (min_le_right (rootMultiplicity a (f-C v)) (rootMultiplicity b (f-C v)))).trans h2
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h1' h2'

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.simple_powerSeries_root_lifts
#print axioms Conjectures.Erdos.P931.LowerEndpoint.simple_fibre_root_lifts
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibre_branch_multiplicity_dvd
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibre_branch_pair_dvd
