module
public import Conjectures.Erdos.P931.LowerEndpointFibreResultant
public import Conjectures.Erdos.P931.LowerEndpointFiveInfinity
public import Conjectures.Erdos.P931.LowerEndpointFiveRamification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The polynomial in Y whose zeros are the fibre-value collisions.
The nonmonic constant is retained explicitly. -/
def fibreCollisionResultant (f g : K[X]) : K[X] :=
  let P := fibreValueResultant f g
  resultant P P.derivative g.natDegree (g.natDegree-1)

/-- The full ordered-difference product formula, valid also on
ramified fibres with repeated root values. -/
theorem fibreCollisionResultant_specialize [IsAlgClosed L] [DecidableEq L] [CharZero L]
    (f g : K[X]) (y : L) (hg : 0<g.natDegree) :
    let s := ((g.map (algebraMap K L)-C y).roots).map (fun a => Polynomial.aeval a f)
    let c := (algebraMap K L g.leadingCoeff)^f.natDegree
    Polynomial.aeval y (fibreCollisionResultant f g)=
      c^(g.natDegree-1) * (s.map (fun a => c * ((s.erase a).map (fun b => a-b)).prod)).prod := by
  intro s c
  have hc : c≠0 := by
    apply pow_ne_zero
    simpa only [map_zero] using ((FaithfulSMul.algebraMap_injective K L).ne
      (leadingCoeff_ne_zero.mpr (show g≠0 by intro h; rw [h,natDegree_zero] at hg; omega)))
  let Q := (s.map fun a => X-C a).prod
  let P := C c*Q
  have hQmon : Q.Monic := monic_multisetProd_X_sub_C _
  have hQdeg : Q.natDegree=g.natDegree := by
    dsimp only [Q,s]
    rw [natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree,natDegree_sub_C,natDegree_map]
  have hPdeg : P.natDegree=g.natDegree := by
    dsimp only [P]
    rw [natDegree_C_mul hc,hQdeg]
  have hPlc : P.leadingCoeff=c := by
    dsimp only [P]
    rw [leadingCoeff_mul,leadingCoeff_C,hQmon.leadingCoeff,mul_one]
  have hProots : P.roots=s := by
    dsimp only [P,Q]
    rw [roots_C_mul _ hc,roots_multiset_prod_X_sub_C]
  have hPSplit : P.Splits := IsAlgClosed.splits _
  have hder : P.derivative.natDegree≤g.natDegree-1 := by rw [natDegree_derivative,hPdeg]
  have heval (a : L) (ha : a∈s) :
      P.derivative.eval a=c*((s.erase a).map (fun b=>a-b)).prod := by
    dsimp only [P,Q]
    rw [derivative_C_mul,eval_mul,eval_C,eval_multiset_prod_X_sub_C_derivative ha]
  have hnorm : fibreSpecialize y (fibreValueResultant f g)=P := by
    rw [fibreValueResultant_specialize f g y hg]
    simp only [P,Q,c,s,Multiset.map_map,Function.comp_apply]
  unfold fibreCollisionResultant
  change (Polynomial.aeval y : K[X]→ₐ[K] L).toRingHom
    (resultant _ _ g.natDegree (g.natDegree-1))=_
  rw [← resultant_map_map,← derivative_map]
  have hnorm' : (fibreValueResultant f g).map (Polynomial.aeval y : K[X]→ₐ[K] L).toRingHom=P := by simpa only [fibreSpecialize_apply] using hnorm
  rw [hnorm',← hPdeg,resultant_eq_prod_eval P P.derivative (P.natDegree-1)
    (by rw [hPdeg]; exact hder) hPSplit,hPlc,hProots,hPdeg]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  exact heval

/-- On the transcendental fibre of primitive polynomial coordinates the
value multiset is nodup, so the actual collision polynomial cannot be
the zero polynomial. This discharges nonvanishing without a convention
about the choice of algebraic closure. -/
theorem fibreCollisionResultant_ne_zero_of_generic [IsAlgClosed L] [DecidableEq L] [CharZero K] [CharZero L]
    (F G : RatFunc K) (hFden : F.denom=1) (hGden : G.denom=1)
    (hgen : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))=⊤)
    (hg : 0<G.num.natDegree) (y : L) (hy : Transcendental K y) :
    fibreCollisionResultant F.num G.num≠0 := by
  let p := G.num.map (algebraMap K L)-C y
  let s := p.roots.map (fun a => Polynomial.aeval a F.num)
  let c := (algebraMap K L G.num.leadingCoeff)^F.num.natDegree
  have hc : c≠0 := by
    apply pow_ne_zero
    simpa only [map_zero] using ((FaithfulSMul.algebraMap_injective K L).ne
      (leadingCoeff_ne_zero.mpr (show G.num≠0 by intro h; rw [h,natDegree_zero] at hg; omega)))
  have hpdeg : p.natDegree=G.num.natDegree := by simp only [p,natDegree_sub_C,natDegree_map]
  have hp : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hpdeg
    omega
  obtain ⟨hcard,_⟩ := primitive_generic_complete_fibre F G hFden hGden hgen hg y hy
  have hpnd : p.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup,IsAlgClosed.card_roots_eq_natDegree,hpdeg]
    exact hcard
  have hroots (a : L) (ha : a∈p.roots) : Polynomial.aeval a G.num=y := by
    have hr := (mem_roots hp).mp ha
    change p.eval a=0 at hr
    simp only [p,eval_sub,eval_C,eval_map] at hr
    exact sub_eq_zero.mp hr
  have hsnd : s.Nodup := by
    dsimp only [s]
    exact hpnd.map_on (fun a ha b hb he => primitive_generic_fibre_injective F G hFden hGden hgen y hy
      (hroots a ha) (hroots b hb) he)
  have hprod : (s.map (fun a => c*((s.erase a).map (fun b=>a-b)).prod)).prod≠0 := by
    intro h
    obtain ⟨a,ha,haz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    have hdprod : ((s.erase a).map (fun b=>a-b)).prod=0 :=
      (mul_eq_zero.mp haz).resolve_left hc
    obtain ⟨b,hb,hb0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hdprod)
    have he := sub_eq_zero.mp hb0
    subst b
    have hle := Multiset.nodup_iff_count_le_one.mp hsnd a
    have hpos : 0<(s.erase a).count a := Multiset.count_pos.mpr hb
    rw [Multiset.count_erase_self] at hpos
    omega
  intro hzero
  have hspec := fibreCollisionResultant_specialize F.num G.num y hg
  change Polynomial.aeval y (fibreCollisionResultant F.num G.num)=
    c^(G.num.natDegree-1)*(s.map (fun a => c*((s.erase a).map (fun b=>a-b)).prod)).prod at hspec
  rw [hzero,map_zero] at hspec
  exact (mul_ne_zero (pow_ne_zero _ hc) hprod) hspec.symm

/-- Nonvanishing over the base field, specializing to the actual generic
parameter in an algebraic closure of K(Y). -/
theorem fibreCollisionResultant_ne_zero [CharZero K]
    (F G : RatFunc K) (hFden : F.denom=1) (hGden : G.denom=1)
    (hgen : IntermediateField.adjoin K ({F,G} : Set (RatFunc K))=⊤)
    (hg : 0<G.num.natDegree) :
    fibreCollisionResultant F.num G.num≠0 := by
  classical
  let E := AlgebraicClosure (RatFunc K)
  let y : E := algebraMap (RatFunc K) E RatFunc.X
  have hy : Transcendental K y :=
    (transcendental_algebraMap_iff (R:=K)
      (FaithfulSMul.algebraMap_injective (RatFunc K) E)).mpr RatFunc.transcendental_X
  exact fibreCollisionResultant_ne_zero_of_generic F G hFden hGden hgen hg y hy

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreCollisionResultant_ne_zero
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreCollisionResultant_specialize
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreCollisionResultant_ne_zero_of_generic
