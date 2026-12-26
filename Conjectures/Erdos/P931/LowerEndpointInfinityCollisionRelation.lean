module
public import Conjectures.Erdos.P931.LowerEndpointInfinityEmbedding
public import Conjectures.Erdos.P931.LowerEndpointInfinityPhaseLoss

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

@[expose] def infinityCleared (p : ℂ[X]) (D : ℕ) : PowerSeries ℂ :=
  ((p.map PowerSeries.C).scaleRoots ((PowerSeries.X : PowerSeries ℂ)^D)).eval 1

variable {D : ℕ} [NeZero D] [Fintype (rootsOfUnity D ℂ)]

@[expose] def infinityValueProduct (f : ℂ[X])
    (lift : rootsOfUnity D ℂ→PowerSeries ℂ) : PowerSeries ℂ :=
  ∏ a : rootsOfUnity D ℂ, ∏ b∈Finset.univ.erase a,
    ((infinityScaled f).eval (lift a)-(infinityScaled f).eval (lift b))

variable {E : Type*} [Field E] [Algebra ℂ E] [IsAlgClosed E] [CharZero E]

/-- Compare the cleared evaluations of the same global discriminant
with the scaled ordered difference product of all lifted phases.
This identity makes the infinity degree bound independent of any
choice of analytic branches. -/
theorem infinity_collision_cleared_eq_of_embedding
    (i : PowerSeries ℂ→ₐ[ℂ] E) (hinj : Function.Injective i)
    (f g : ℂ[X]) (hd : g.natDegree=D) (lam : ℂ) (hlam : lam≠0)
    (lift : rootsOfUnity D ℂ→PowerSeries ℂ)
    (hlc : ∀ a, PowerSeries.constantCoeff (lift a)=lam*((a:ℂˣ):ℂ))
    (hlr : ∀ a,(infinityEquation g).IsRoot (lift a)) :
    let δ := fibreCollisionResultant f g
    let c := PowerSeries.C g.leadingCoeff ^ f.natDegree
    (PowerSeries.X : PowerSeries ℂ)^(f.natDegree * (D*(D-1))) * infinityCleared δ D =
      PowerSeries.X^(D*δ.natDegree) * ((c^(D-1)*c^D)*infinityValueProduct f lift) := by
  classical
  intro δ c
  let x := i (PowerSeries.X : PowerSeries ℂ)
  let beta := fun a : rootsOfUnity D ℂ => i (lift a)/x
  let y := (x^D)⁻¹
  let P := ∏ a : rootsOfUnity D ℂ,∏ b∈Finset.univ.erase a,
    (Polynomial.aeval (beta a) f-Polynomial.aeval (beta b) f)
  have hx : x≠0 := by dsimp only [x]; simpa using hinj.ne PowerSeries.X_ne_zero
  have hc : (Finset.univ : Finset (rootsOfUnity D ℂ)).card=D := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  have hy : i (((PowerSeries.X : PowerSeries ℂ)^D))≠0 := by
    rw [map_pow]; exact pow_ne_zero _ hx
  have hrev : i (infinityCleared δ D)=x^(D*δ.natDegree)*Polynomial.aeval y δ := by
    have hh := infinity_scaled_eval_embedding i δ ((PowerSeries.X : PowerSeries ℂ)^D) 1 hy
    rw [map_pow,map_one,one_div,← pow_mul] at hh
    exact hh
  have hval (a : rootsOfUnity D ℂ) :
      i ((infinityScaled f).eval (lift a))=x^f.natDegree*Polynomial.aeval (beta a) f :=
    infinity_scaled_eval_embedding i f PowerSeries.X (lift a) hx
  have hprod : i (infinityValueProduct f lift)=x^(f.natDegree*(D*(D-1)))*P := by
    unfold infinityValueProduct
    simp_rw [map_prod,map_sub,hval,← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      show Fintype.card (rootsOfUnity D ℂ)=D by simpa only [Finset.card_univ] using hc]
    rw [← pow_mul,Finset.prod_const,Finset.card_univ,show Fintype.card (rootsOfUnity D ℂ)=D by simpa only [Finset.card_univ] using hc,← pow_mul]
    change x^(f.natDegree*(D-1)*D)*P=_
    congr 2
    ring
  have hroots := infinity_actual_fibre_roots i hinj g hd lam hlam lift hlc hlr
  change (g.map (algebraMap ℂ E)-C y).roots=(Finset.univ : Finset (rootsOfUnity D ℂ)).val.map beta at hroots
  have hh := fibreCollisionResultant_labelled f g y (show 0<g.natDegree by rw [hd]; exact NeZero.pos _) Finset.univ beta hroots
  have hC : i c=(algebraMap ℂ E g.leadingCoeff)^f.natDegree := by
    dsimp only [c]
    rw [map_pow]
    congr 1
    exact i.commutes _
  have hδ : Polynomial.aeval y δ=((i c)^(D-1)*(i c)^D)*P := by
    simpa only [δ,hd,hc,hC,P] using hh
  apply hinj
  simp only [map_mul,map_pow]
  change x^(f.natDegree*(D*(D-1)))*i (infinityCleared δ D)=
    x^(D*δ.natDegree)*((i c^(D-1)*i c^D)*i (infinityValueProduct f lift))
  rw [hrev,hδ,hprod]
  ring

/-- The same polynomial identity over the original series ring, using
its fraction field's algebraic closure to justify the comparison. -/
theorem infinity_collision_cleared_eq
    (f g : ℂ[X]) (hd : g.natDegree=D) (lam : ℂ) (hlam : lam≠0)
    (lift : rootsOfUnity D ℂ→PowerSeries ℂ)
    (hlc : ∀ a, PowerSeries.constantCoeff (lift a)=lam*((a:ℂˣ):ℂ))
    (hlr : ∀ a,(infinityEquation g).IsRoot (lift a)) :
    let δ := fibreCollisionResultant f g
    let c := PowerSeries.C g.leadingCoeff ^ f.natDegree
    (PowerSeries.X : PowerSeries ℂ)^(f.natDegree * (D*(D-1))) * infinityCleared δ D =
      PowerSeries.X^(D*δ.natDegree) * ((c^(D-1)*c^D)*infinityValueProduct f lift) := by
  let Q := FractionRing (PowerSeries ℂ)
  let E := AlgebraicClosure Q
  let i : PowerSeries ℂ→ₐ[ℂ] E := IsScalarTower.toAlgHom ℂ (PowerSeries ℂ) E
  have hinj : Function.Injective i := by
    change Function.Injective (algebraMap (PowerSeries ℂ) E)
    rw [IsScalarTower.algebraMap_eq (PowerSeries ℂ) Q E]
    exact (algebraMap Q E).injective.comp (IsFractionRing.injective (PowerSeries ℂ) Q)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  exact infinity_collision_cleared_eq_of_embedding i hinj f g hd lam hlam lift hlc hlr

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_collision_cleared_eq_of_embedding
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_collision_cleared_eq
