module
public import Conjectures.Erdos.P931.IntegerHomogeneousRows
public import Conjectures.Erdos.P931.IntegerKernelLift

@[expose] public section

/-!
# One genuine primitive projective point for all integer systems

Bind the rational leading ratio of the actual normalized single-pole
pair once. Every ordinary monomial system with a verified exact full
Taylor row cover and true modular pivot acts on the same primitive
numerator and denominator, even if one of them reduces to zero.
No numeric projective-point coverage is assumed inside this proof.
-/
namespace Conjectures.Erdos.P931.IntegerCommonProjective
open Matrix ProjectiveTransport GeneralFirstOrder IntegerHomogeneousRows
open IntegerProjectiveBridge IntegerProjectiveLeadingTest IntegerKernelLift
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

def centeredIntegerLabels (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (labelZ k)

theorem centeredIntegerLabels_card (k : ℕ) : (centeredIntegerLabels k).card=k := by
  unfold centeredIntegerLabels
  rw [Finset.card_image_of_injective _ (by
    intro i j h
    unfold labelZ at h
    omega),Finset.card_range]

theorem centeredIntegerLabels_cast [CharZero K] [DecidableEq K] (k : ℕ) :
    (centeredIntegerLabels k).image (fun i : ℤ => (i:K))=centeredLabels k := by
  unfold centeredIntegerLabels centeredLabels
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply,labelZ,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_one,Int.cast_natCast]

/-- The actual Laurent leading ratio used by the closed differential
criterion. Both denominators will be proved to equal one. -/
def actualRatio (F G : InfinityPoleMap K) (d : ℕ) : K :=
  (G.map.num.leadingCoeff/G.map.denom.leadingCoeff)/
    (F.map.num.leadingCoeff/F.map.denom.leadingCoeff)^d

/-- Not a rational coefficient-field assumption: the leading ratio
of the actual centered one-pole pair is rational and nonzero, by
the already verified complete-fibre trace. -/
theorem actualRatio_rational [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (k l : ℕ) (F G : InfinityPoleMap K)
    (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1)
    (d : ℕ) (hd : 0<d) (hD : G.M=d*F.M) (hsize : d+1<k) :
    ∃ q : ℚ,q≠0 ∧ algebraMap ℚ K q=actualRatio F G d := by
  have hpF : pPoles F.map={none} := by
    rw [infinityMap_pPoles,hFP]
    simp [finiteLift]
  have hpG : pPoles G.map={none} := by
    rw [infinityMap_pPoles,hGP]
    simp [finiteLift]
  have hdeg : pDegree G.map=(d:ℤ)*pDegree F.map := by
    rw [infinityMap_degree,infinityMap_degree,hD,Nat.cast_mul]
  have hsub :
      F.marks (centeredLabels k) \ G.marks (centeredLabels l) ⊆
        exceptional (centeredLabels k) (centeredLabels l) F G := by
    intro a ha
    unfold exceptional
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
  have hbad :
      (pMarks F.map ((centeredIntegerLabels k).image fun i : ℤ => (i:K)) \
       pMarks G.map ((centeredIntegerLabels l).image fun j : ℤ => (j:K))).card≤1 := by
    rw [centeredIntegerLabels_cast,centeredIntegerLabels_cast,
      infinityMap_pMarks,infinityMap_pMarks,lift_sdiff_card]
    exact (Finset.card_le_card hsub).trans hj
  obtain ⟨q,hq,hqc⟩ := rational_leading_ratio_projective F.map G.map none
    (centeredIntegerLabels k) (centeredIntegerLabels l) d
    (infinityMap_nonConstant F) (infinityMap_nonConstant G) hpF hpG hd hdeg
    (by rwa [centeredIntegerLabels_card]) hbad
  have hF := denom_one_of_sole_infinity F.map hpF
  have hG := denom_one_of_sole_infinity G.map hpG
  refine ⟨q,hq,?_⟩
  simpa only [actualRatio,hF,hG,Polynomial.leadingCoeff_one,div_one,parameterChange,AlgHom.id_apply] using hqc

variable {ι : Type*} {n : ℕ}

/-- The two exact weight formulas select precisely the same
top support, including all pre-reduction columns. -/
theorem columnWeight_eq (k l d : ℕ) (c : Col n) :
    columnWeight k l d c.u c.v c.s=IntegerTiedLeading.integerWeight k l d c := by
  unfold columnWeight IntegerTiedLeading.integerWeight IntegerTiedLeading.lateExponent
  ring

theorem tiedSum_eq_tiedTop (k l d : ℕ) (W : ℤ) (S : Finset ι)
    (cols : ι→Col n) (w : ι→ℤ) (c : K) :
    IntegerTiedLeading.tiedSum k l d W S (fun i=>(w i:K)) cols c =
      tiedTop (topIndices S k l d (fun i=>(cols i).u) (fun i=>(cols i).v)
        (fun i=>(cols i).s) W) l d (fun i=>(cols i).v) (fun i=>(cols i).s) w c := by
  unfold IntegerTiedLeading.tiedSum tiedTop topIndices
  simp only [columnWeight_eq,IntegerTiedLeading.lateExponent,lateExponent]

/-- Only ordinary monomial systems are represented here. The exact
rational row coverage, concrete pivot partition/determinant, and
pre-reduction exponent range are all checked mathematical data.
The special Bernstein system must supply its own semantic bridge. -/
structure MonomialSystem (k l d p : ℕ) where
  n : ℕ
  N : ℕ
  R : ℕ
  free : ℕ
  A : ℕ
  B : ℕ
  hn : 0<n
  hA : 0<A
  hB : 0<B
  cols : Fin N→Col n
  U : Matrix (Fin R) (Fin N) ℤ
  comb : Need→List (Fin R×ℚ)
  cover : homogeneousCoverCheck k l A B cols U comb=true
  pivot : Fin R ⊕ Fin free ≃ Fin N
  pivot_nonzero : ((pivotBlock U pivot).det:ZMod p)≠0
  W : ℤ
  hw : ∀ i,IntegerTiedLeading.integerWeight k l d (cols i)≤ W
  budget : W≤ closedIntegerWeight k l d n A B
  lo : ℤ
  hi : ℤ
  exponent_bounds : ∀ i∈topIndices Finset.univ k l d (fun i=>(cols i).u)
      (fun i=>(cols i).v) (fun i=>(cols i).s) W,
    lo≤lateExponent l (cols i).v (cols i).s ∧ lateExponent l (cols i).v (cols i).s≤hi

def MonomialSystem.top {k l d p : ℕ} (sys : MonomialSystem k l d p) : Finset (Fin sys.N) :=
  topIndices Finset.univ k l d (fun i=>(sys.cols i).u) (fun i=>(sys.cols i).v)
    (fun i=>(sys.cols i).s) sys.W

def MonomialSystem.value {k l d p : ℕ} (sys : MonomialSystem k l d p)
    (z : Fin sys.N→ZMod p) (a b : ZMod p) : ZMod p :=
  homogeneousTopLinear sys.top l d (fun i=>(sys.cols i).v) (fun i=>(sys.cols i).s)
    z sys.lo sys.hi a b

/-- The fixed rational q is an explicit input here; every system
uses exactly q.num/q.den, rather than selecting a new residue point. -/
theorem common_q_kernel [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (k l d p : ℕ) [Fact p.Prime] (F G : InfinityPoleMap K)
    (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1)
    (hd : 0<d) (hD : G.M=d*F.M)
    (q : ℚ) (hq : q≠0) (hqc : algebraMap ℚ K q=actualRatio F G d)
    (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p)
    (hz : reduceMat p sys.U *ᵥ z=0) :
    sys.value z (q.num:ZMod p) (q.den:ZMod p)=0 := by
  unfold MonomialSystem.value
  apply all_mod_kernel_top_zero p sys.U sys.pivot sys.pivot_nonzero
    sys.top l d (fun i=>(sys.cols i).v) (fun i=>(sys.cols i).s)
    sys.lo sys.hi (q.num:ZMod p) (q.den:ZMod p) _ z hz
  intro w hw
  have e := centered_closed_kernel_tied k l F G hFP hGP hj d hd hD sys.A sys.B
    sys.hn sys.hA sys.hB sys.cols sys.U sys.comb sys.cover sys.W sys.hw sys.budget w hw
  rw [tiedSum_eq_tiedTop] at e
  have hfrac : (q.num:K)/(q.den:K)=actualRatio F G d :=
    (rat_cast_primitive_fraction q).symm.trans hqc
  have ht := tiedTop_zero_iff_homogeneous sys.top l d
    (fun i=>(sys.cols i).v) (fun i=>(sys.cols i).s) w sys.lo sys.hi
    q.num q.den (actualRatio F G d) (Rat.num_ne_zero.mpr hq) q.den_ne_zero
    hfrac sys.exponent_bounds
  have eZ := ht.mp e
  simpa only [Int.cast_natCast] using
    homogeneousTop_zero_mod sys.top l d (fun i=>(sys.cols i).v) (fun i=>(sys.cols i).s)
      w sys.lo sys.hi q.num (q.den:ℤ) p eZ

/-- One actual nonzero rational q and its fixed primitive pair
simultaneously annihilate the residue kernels of ALL verified
ordinary systems. This is the relevant analytic conclusion before
the finite numeric projective-point exclusion. -/
theorem common_primitive_pair [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (k l d p : ℕ) [Fact p.Prime] (F G : InfinityPoleMap K)
    (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1)
    (hd : 0<d) (hD : G.M=d*F.M) (hsize : d+1<k) :
    ∃ q : ℚ,q≠0 ∧ algebraMap ℚ K q=actualRatio F G d ∧
      ((q.num:ZMod p)≠0 ∨ (q.den:ZMod p)≠0) ∧
      ∀ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
        reduceMat p sys.U *ᵥ z=0 → sys.value z (q.num:ZMod p) (q.den:ZMod p)=0 := by
  obtain ⟨q,hq,hqc⟩ := actualRatio_rational k l F G hFP hGP hj d hd hD hsize
  refine ⟨q,hq,hqc,reduced_pair_mod_nonzero q p,?_⟩
  intro sys z hz
  exact common_q_kernel k l d p F G hFP hGP hj hd hD q hq hqc sys z hz

/-- The remaining finite numerical task is an honest coverage of the
whole projective residue line by concrete ordinary systems and their
actual nonvanishing kernel vectors. No exclusion is embedded in a
Taylor or geometry assumption. -/
theorem no_centered_of_projective_exclusion [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (k l d p : ℕ) [Fact p.Prime] (F G : InfinityPoleMap K)
    (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1)
    (hd : 0<d) (hD : G.M=d*F.M) (hsize : d+1<k)
    (hcheck : ∀ a b : ZMod p,a≠0 ∨ b≠0 →
      ∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
        reduceMat p sys.U *ᵥ z=0 ∧ sys.value z a b≠0) : False := by
  obtain ⟨q,_hq,_hqc,hpair,hall⟩ := common_primitive_pair k l d p
    F G hFP hGP hj hd hD hsize
  obtain ⟨sys,z,hz,hnz⟩ := hcheck (q.num:ZMod p) (q.den:ZMod p) hpair
  exact hnz (hall sys z hz)

end
end Conjectures.Erdos.P931.IntegerCommonProjective

#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.centeredIntegerLabels_card
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.centeredIntegerLabels_cast
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.actualRatio_rational
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.columnWeight_eq
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.tiedSum_eq_tiedTop
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.common_q_kernel
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.common_primitive_pair
#print axioms Conjectures.Erdos.P931.IntegerCommonProjective.no_centered_of_projective_exclusion
