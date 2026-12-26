module
public import Erdos931.Geometry.Strict.StrictOddLinearDimension
public import Erdos931.Geometry.Interior.StrictInteriorCubicCaps

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The actual even-late kernel retains precisely the even total
parity of Y and Z in the original cubic rectangle. -/
def strictEvenCap (k l M D : ℕ) (i : StrictShiftIndex 3 (l-2)) : ℕ :=
  if (i.1.val+i.2.val)%2=0 then strictCubicCap k l M D i else 0

abbrev strictEvenSpace (k l M D j : ℕ) :=
  strictAPKernel (K:=K) k l (fun i : StrictShiftIndex 3 (l-2)=>strictEvenCap k l M D i-j)

omit [CharZero K] in
theorem strictEvenSpace_odd_zero (k l M D j : ℕ)
    (p : strictEvenSpace (K:=K) k l M D j) (i : StrictShiftIndex 3 (l-2))
    (hi : (i.1.val+i.2.val)%2≠0) : p.val i=0 := by
  ext r
  rw [coeff_zero]
  exact p.property.1 i r (by simp [strictEvenCap,hi])

omit [CharZero K] in
theorem strictEvenSpace_le_cubic (k l M D j : ℕ) :
    strictEvenSpace (K:=K) k l M D j≤strictCubicSpace (K:=K) k l M D j := by
  apply strictAPKernel_cap_mono
  intro i
  unfold strictEvenCap
  split <;> omega

variable [IsAlgClosed K]

theorem strictEvenSpace_vanishes (k l j : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictEvenSpace (K:=K) k l F.M G.M j) :
    ∑ s : Fin 4,strictBivEval F.map G.map (strictRowBivPoly p.val s)*
        (strictAPRationalRatio k l F.map G.map)^s.val=0 :=
  strictCubicSpace_vanishes k l j F G hp he hinf hfin
    ⟨p.val,strictEvenSpace_le_cubic k l F.M G.M j p.property⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEvenSpace_odd_zero
#print axioms Conjectures.Erdos.P931.strictEvenSpace_le_cubic
#print axioms Conjectures.Erdos.P931.strictEvenSpace_vanishes
