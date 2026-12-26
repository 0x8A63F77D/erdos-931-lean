module
public import Erdos931.Geometry.Interior.StrictInteriorKernelRows

@[expose] public section

/-! Actual cubic AP-kernel rows vanish on an actual pair of maps when
their original supported columns have the strict divisor margin. -/
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators LaurentSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

omit [DecidableEq K] in
/-- At a genuine pole at infinity the marked logarithmic differential
is nonzero, by its already verified leading Laurent coefficient. -/
theorem strictKernel_markedLogForm_nonzero (I : Finset K) (F : InfinityPoleMap K) :
    markedLogForm I F.map≠0 := by
  obtain ⟨hF,hc⟩ := infinityLead F.map (mapNe F)
  rw [mapInfinity] at hF hc
  have h := (poleLog I (mapPositive F) hF hc).2
  intro hz
  rw [← inverseMarked,hz,map_zero,mul_zero] at h
  exact h (by simp)

def strictAPRationalRatio (k l : ℕ) (F G : RatFunc K) : RatFunc K :=
  markedLogForm (strictAPLabels l) G / markedLogForm (strictAPLabels k) F

theorem strictAPRationalRatio_nonzero (k l : ℕ) (F G : InfinityPoleMap K) :
    strictAPRationalRatio k l F.map G.map≠0 :=
  div_ne_zero (strictKernel_markedLogForm_nonzero _ G) (strictKernel_markedLogForm_nonzero _ F)

variable [IsAlgClosed K]

/-- Main row vanishing bridge: original cubic AP row coefficients
and checked scalar weight inequalities imply the true bivariate
relation with the actual logarithmic derivative ratio. -/
theorem strictRow_cubic_vanishes (k l m : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : StrictShiftIndex 3 m→K[X])
    (hgrid : ∀ i∈strictAPLabels k,∀ j∈strictAPLabels l,
      strictGridValue p i j (strictAPResidue k l i j)=0)
    (hw : strictKernelWeights k l F.M G.M 1 1 (strictRowColumnSet p) strictRowCol) :
    ∑ s : Fin 4,strictBivEval F.map G.map (strictRowBivPoly p s)*
      (strictAPRationalRatio k l F.map G.map)^s.val=0 := by
  let I : Finset K := strictAPLabels k
  let J : Finset K := strictAPLabels l
  let ω := markedLogForm I F.map
  let θ := markedLogForm J G.map
  have hω : ω≠0 := strictKernel_markedLogForm_nonzero I F
  have ht := strictRow_cubic_TaylorOK k l p hgrid
  have hW : strictKernelWeights I.card J.card F.M G.M 1 1 (strictRowColumnSet p) strictRowCol := by
    change strictKernelWeights (strictAPLabels (K:=K) k).card (strictAPLabels (K:=K) l).card
      F.M G.M 1 1 _ _
    rw [strictAPLabels_card,strictAPLabels_card]
    exact hw
  have hz := strictKernel_vanishes I J F G hp hj hinf hfin 1 1
    (strictRowColumnSet p) (fun a=>(p a.1).coeff a.2) strictRowCol ht hW
  have hclear := clearEval (strictRowColumnSet p)
      (fun a=>algebraMap K (RatFunc K) ((p a.1).coeff a.2)) strictRowCol
      F.map G.map ω θ hω
  have he : ω^3*GeneralFirstOrder.eval (strictRowColumnSet p)
      (fun a=>algebraMap K (RatFunc K) ((p a.1).coeff a.2)) strictRowCol
      F.map G.map (θ/ω)=0 := hclear.trans hz
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 3 hω)
  change _=0
  rw [← strictRow_eval_actual]
  exact he'

/-- Every member of the actual polynomial grid kernel is a genuine
vanishing row once all of its nonzero columns satisfy the strict
weight budget. This is precisely the vanishing interface consumed
by the verified full-support rank obstruction. -/
theorem strictAPKernel_cubic_vanishes (k l m : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (d : StrictShiftIndex 3 m→ℕ)
    (hw : ∀ p : strictAPKernel (K:=K) k l d,
      strictKernelWeights k l F.M G.M 1 1 (strictRowColumnSet p.val) strictRowCol) :
    ∀ p : strictAPKernel (K:=K) k l d,∑ s : Fin 4,strictBivEval F.map G.map
      (strictRowBivPoly p.val s)*(strictAPRationalRatio k l F.map G.map)^s.val=0 :=
  fun p=>strictRow_cubic_vanishes k l m F G hp hj hinf hfin p.val p.property.2 (hw p)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictKernel_markedLogForm_nonzero
#print axioms Conjectures.Erdos.P931.strictAPRationalRatio_nonzero
#print axioms Conjectures.Erdos.P931.strictRow_cubic_vanishes
#print axioms Conjectures.Erdos.P931.strictAPKernel_cubic_vanishes
