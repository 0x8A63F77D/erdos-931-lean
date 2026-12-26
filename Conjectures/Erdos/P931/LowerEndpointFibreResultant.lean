module
public import Conjectures.Erdos.P931.LowerEndpointPrimitiveFiber
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Coefficients K[Y][Z] of the two polynomials in the fibre parameter. -/
def fibreCoeff : K →+* K[X][X] := Polynomial.C.comp Polynomial.C

def fibreEquation (g : K[X]) : K[X][X][X] :=
  g.map fibreCoeff - C (C X)

def fibreValueEquation (f : K[X]) : K[X][X][X] :=
  C X - f.map fibreCoeff

/-- A literal elimination polynomial in Y,Z, constructed over the base
field. No choice of algebraic roots is needed to define it. -/
def fibreValueResultant (f g : K[X]) : K[X][X] :=
  resultant (fibreEquation g) (fibreValueEquation f) g.natDegree f.natDegree

@[expose] def fibreSpecialize (y : L) : K[X][X] →+* L[X] :=
  Polynomial.mapRingHom ((Polynomial.aeval y : K[X] →ₐ[K] L).toRingHom)

theorem fibreSpecialize_apply (y : L) (p : K[X][X]) :
    fibreSpecialize y p=p.map (Polynomial.aeval y : K[X]→ₐ[K] L).toRingHom := rfl

theorem fibreEquation_specialize (g : K[X]) (y : L) :
    (fibreEquation g).map (fibreSpecialize y)=
      (g.map (algebraMap K L)-C y).map Polynomial.C := by
  simp only [fibreEquation,fibreCoeff,fibreSpecialize]
  ext a
  simp [RingHom.comp_apply]

theorem fibreValueEquation_specialize (f : K[X]) (y : L) :
    (fibreValueEquation f).map (fibreSpecialize y)=
      C X - (f.map (algebraMap K L)).map (Polynomial.C : L →+* L[X]) := by
  simp only [fibreValueEquation,fibreCoeff,map_map,fibreSpecialize]
  ext a
  simp [RingHom.comp_apply]

/-- Specializing the first variable commutes with the elimination
determinant. The result is the degree-D root-value product in Z,
up to a nonzero constant when g has positive degree. -/
theorem fibreValueResultant_specialize [IsAlgClosed L]
    (f g : K[X]) (y : L) (hg : 0<g.natDegree) :
    fibreSpecialize y (fibreValueResultant f g)=
      C ((algebraMap K L g.leadingCoeff)^f.natDegree) *
        (((g.map (algebraMap K L)-C y).roots).map
          (fun a : L => X-C (Polynomial.aeval a f))).prod := by
  let p := g.map (algebraMap K L)-C y
  let P := p.map (Polynomial.C : L →+* L[X])
  let Q := C (X:L[X])-(f.map (algebraMap K L)).map (Polynomial.C : L →+* L[X])
  have hpdeg : p.natDegree=g.natDegree := by simp only [p,natDegree_sub_C,natDegree_map]
  have hPdeg : P.natDegree=g.natDegree := by dsimp only [P]; rw [natDegree_map_eq_of_injective C_injective,hpdeg]
  have hpLC : p.leadingCoeff=algebraMap K L g.leadingCoeff := by
    dsimp only [p]
    rw [leadingCoeff_sub_of_degree_lt]
    · exact leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective K L) _
    · apply lt_of_le_of_lt degree_C_le
      exact natDegree_pos_iff_degree_pos.mp (by simpa using hg)
  have hQdeg : Q.natDegree≤f.natDegree := by
    dsimp only [Q]
    have hm : ((f.map (algebraMap K L)).map (Polynomial.C : L →+* L[X])).natDegree≤f.natDegree :=
      natDegree_map_le.trans (natDegree_map_le (p:=f))
    exact (natDegree_sub_le_of_le (show (C (X:L[X])).natDegree≤f.natDegree by rw [natDegree_C]; exact Nat.zero_le _) hm).trans (by rw [max_self])
  have hpSplit : p.Splits := IsAlgClosed.splits _
  have hPSplit : P.Splits := hpSplit.map _
  have heval (a : L) : Q.eval (C a)=X-C (Polynomial.aeval a f) := by
    simp only [Q,eval_sub,eval_C,eval_map,eval₂_at_apply,eval_map,aeval_def]
  unfold fibreValueResultant
  rw [← resultant_map_map, fibreEquation_specialize, fibreValueEquation_specialize]
  change P.resultant Q g.natDegree f.natDegree=_
  rw [← hPdeg, resultant_eq_prod_eval P Q f.natDegree hQdeg hPSplit,
    show P.leadingCoeff=C (algebraMap K L g.leadingCoeff) by
      dsimp only [P]; rw [leadingCoeff_map_of_injective C_injective,hpLC],
    ← map_pow]
  rw [show P.roots=p.roots.map (Polynomial.C : L →+* L[X]) from hpSplit.roots_map _]
  rw [Multiset.map_map]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a _
  exact heval a

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreEquation_specialize
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreValueResultant_specialize
