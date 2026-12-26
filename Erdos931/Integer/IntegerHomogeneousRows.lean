module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumeric
public import Erdos931.Integer.IntegerTiedLeading

@[expose] public section

/-!
# Homogeneous exact Taylor row cover for integer slopes

The entire integer row kernel must satisfy the true finite Taylor
conditions. Unlike the noninteger system, there is no distinguished
top coefficient. The full-row generator and exact denominator scaling
are reused from GeneralFirstOrderNumeric. Compressed rows are accepted
only by exact rational cover of every full actual Taylor row.
-/
namespace Conjectures.Erdos.P931.IntegerHomogeneousRows
open Matrix GeneralFirstOrder IntegerClosedDivisor IntegerTiedLeading
open scoped BigOperators
noncomputable section

variable {n N R : ℕ}

/-- Entire original row, with all tied top columns treated exactly
like the other columns. -/
def homogeneousRowSum (k l : ℕ) (a : Need) (w : Fin N→ℚ) (cols : Fin N→Col n) : ℚ :=
  ∑ j : Fin N,(intEntry k l a (cols j):ℚ)*w j

theorem homogeneousRowSum_scaled (k l : ℕ) (a : Need) (w : Fin N→ℚ) (cols : Fin N→Col n) :
    homogeneousRowSum k l a w cols = ((needCentre k l a).den:ℚ)^(n-a.t) *
      taylor Finset.univ w cols (labelQ k a.i) (labelQ l a.j)
        (needCentre k l a) (rawIndex a) := by
  unfold homogeneousRowSum taylor
  simp only [intEntry_sound]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- All ordinary Taylor rows of the centered arithmetic labels
are included, regardless of parity or compression in a chosen
integer matrix. -/
theorem TaylorOK_of_homogeneous_fullRows (k l A B : ℕ) (hA : 0<A) (hB : 0<B)
    (w : Fin N→ℚ) (cols : Fin N→Col n)
    (h : ∀ a∈needs k l n A B,homogeneousRowSum k l a w cols=0) :
    TaylorOK (centeredLabels k) (centeredLabels l) A B Finset.univ w cols := by
  intro i hi j hj x y hx hy hc p _ hw
  obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hj
  let a : Need := ⟨i',j',x,y,p.1,p.2.1,p.2.2⟩
  have ha : a∈needs k l n A B := need_mem k l n A B hA hB a
    (Finset.mem_range.mp hi') (Finset.mem_range.mp hj') hx hy hc hw
  have e := h a ha
  rw [homogeneousRowSum_scaled] at e
  have hq : ((needCentre k l a).den:ℚ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt (needCentre k l a).den_pos)
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hq)

/-- A computable, characteristic-zero cover of all actual Taylor
rows by the given compressed integer rows. This is not a modular
row-span test. No selected top term is normalized to 1. -/
def homogeneousCoverCheck (k l A B : ℕ) (cols : Fin N→Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (comb : Need→List (Fin R×ℚ)) : Bool :=
  (needs k l n A B).all fun a => decide
    (∀ j : Fin N,(intEntry k l a (cols j):ℚ)=combine (comb a) (fun i => (U i j:ℚ)))

private theorem combine_zero (a : List (Fin R×ℚ)) :
    combine a (fun _ => 0)=0 := by
  induction a with
  | nil => simp [combine]
  | cons t ts ih =>
    simp only [combine,List.map_cons,List.sum_cons,mul_zero,zero_add]
    simpa only [combine,mul_zero] using ih

/-- A genuine integer matrix kernel gives zero against every
exact rational linear combination of its rows. -/
theorem combine_integer_kernel (U : Matrix (Fin R) (Fin N) ℤ) (w : Fin N→ℤ)
    (h : U *ᵥ w=0) (a : List (Fin R×ℚ)) :
    (∑ j : Fin N,combine a (fun i => (U i j:ℚ))*(w j:ℚ))=0 := by
  have hq (i : Fin R) : ∑ j : Fin N,(U i j:ℚ)*(w j:ℚ)=0 := by
    have e := congrFun h i
    change (∑ j : Fin N,U i j*w j)=0 at e
    exact_mod_cast e
  have e := combine_solution U (fun _=>0) (fun j=>(w j:ℚ))
    (by intro i; simpa using hq i) a
  change (∑ j : Fin N,combine a (fun i => (U i j:ℚ))*(w j:ℚ))+
    combine a (fun _=>0)=0 at e
  rw [combine_zero,add_zero] at e
  exact e

/-- Every integral vector in the true compressed integer kernel
satisfies the entire original characteristic-zero Taylor system. -/
theorem TaylorOK_of_homogeneous_cover (k l A B : ℕ) (hA : 0<A) (hB : 0<B)
    (cols : Fin N→Col n) (U : Matrix (Fin R) (Fin N) ℤ)
    (comb : Need→List (Fin R×ℚ)) (hcover : homogeneousCoverCheck k l A B cols U comb=true)
    (w : Fin N→ℤ) (hw : U *ᵥ w=0) :
    TaylorOK (centeredLabels k) (centeredLabels l) A B Finset.univ
      (fun i=>(w i:ℚ)) cols := by
  apply TaylorOK_of_homogeneous_fullRows k l A B hA hB
  intro a ha
  have hC : ∀ j : Fin N,(intEntry k l a (cols j):ℚ)=
      combine (comb a) (fun i => (U i j:ℚ)) :=
    of_decide_eq_true (List.all_eq_true.mp hcover a ha)
  unfold homogeneousRowSum
  simp_rw [hC]
  exact combine_integer_kernel U w hw (comb a)

/-- The same integer vector, with its original coefficients,
is finite-correct over the actual characteristic-zero coefficient
field. This is ordinary exact rational base change. -/
theorem TaylorOK_homogeneous_cast {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (k l A B : ℕ) (hA : 0<A) (hB : 0<B)
    (cols : Fin N→Col n) (U : Matrix (Fin R) (Fin N) ℤ)
    (comb : Need→List (Fin R×ℚ)) (hcover : homogeneousCoverCheck k l A B cols U comb=true)
    (w : Fin N→ℤ) (hw : U *ᵥ w=0) :
    TaylorOK (centeredLabels (K:=K) k) (centeredLabels l) A B Finset.univ
      (fun i=>(w i:K)) cols := by
  have ht := TaylorOK_of_homogeneous_cover k l A B hA hB cols U comb hcover w hw
  have h := TaylorOK_map (algebraMap ℚ K) _ _ A B Finset.univ _ cols ht
  rw [centeredLabels_map,centeredLabels_map] at h
  simpa only [map_intCast] using h

/-- The exact integer weight budget before multiplying it by the
unknown positive early degree. -/
def closedIntegerWeight (k l d n A B : ℕ) : ℤ :=
  ((k:ℤ)-1)*n-(k:ℤ)*A-(l:ℤ)*d*B

/-- Entire honest integer kernel forces the actual tied Laurent
leading expression to vanish for the real centered normalized
one-pole model. No degree bound is used. The remaining projective
homogenization/prime lift is a separate already-checked component. -/
theorem centered_closed_kernel_tied {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (k l : ℕ) (F G : InfinityPoleMap K)
    (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1)
    (d : ℕ) (hd : 0<d) (hD : G.M=d*F.M)
    (A B : ℕ) (hn : 0<n) (hA : 0<A) (hB : 0<B)
    (cols : Fin N→Col n) (U : Matrix (Fin R) (Fin N) ℤ)
    (comb : Need→List (Fin R×ℚ)) (hcover : homogeneousCoverCheck k l A B cols U comb=true)
    (W : ℤ) (hw : ∀ i,integerWeight k l d (cols i)≤ W)
    (hbudget : W≤ closedIntegerWeight k l d n A B)
    (w : Fin N→ℤ) (hker : U *ᵥ w=0) :
    tiedSum k l d W Finset.univ (fun i=>(w i:K)) cols
      ((G.map.num.leadingCoeff/G.map.denom.leadingCoeff)/
        (F.map.num.leadingCoeff/F.map.denom.leadingCoeff)^d)=0 := by
  have hK : (centeredLabels (K:=K) k).card=k := cards k
  have hL : (centeredLabels (K:=K) l).card=l := cards l
  have ht := TaylorOK_homogeneous_cast (K:=K) k l A B hA hB cols U comb hcover w hker
  have hw' : ∀ i∈(Finset.univ : Finset (Fin N)),
      integerWeight (centeredLabels (K:=K) k).card (centeredLabels (K:=K) l).card
        d (cols i)≤ W := by
    intro i _
    rw [hK,hL]
    exact hw i
  have hb' : (F.M:ℤ)*W≤ closedWeightBudget (centeredLabels (K:=K) k).card
      (centeredLabels (K:=K) l).card F.M G.M n A B := by
    rw [hK,hL]
    calc
      _ ≤ (F.M:ℤ)*closedIntegerWeight k l d n A B :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by
        rw [hD]
        unfold closedIntegerWeight closedWeightBudget
        push_cast
        ring
  have h := singlePole_closed_tied_zero (centeredLabels k) (centeredLabels l) F G
    hFP hGP hj d hd hD A B hn hA hB Finset.univ (fun i=>(w i:K)) cols W ht hw' hb'
  simpa only [hK,hL] using h

end
end Conjectures.Erdos.P931.IntegerHomogeneousRows

#print axioms Conjectures.Erdos.P931.IntegerHomogeneousRows.homogeneousRowSum_scaled
#print axioms Conjectures.Erdos.P931.IntegerHomogeneousRows.TaylorOK_of_homogeneous_fullRows
#print axioms Conjectures.Erdos.P931.IntegerHomogeneousRows.combine_integer_kernel
#print axioms Conjectures.Erdos.P931.IntegerHomogeneousRows.TaylorOK_of_homogeneous_cover
#print axioms Conjectures.Erdos.P931.IntegerHomogeneousRows.TaylorOK_homogeneous_cast
#print axioms Conjectures.Erdos.P931.IntegerHomogeneousRows.centered_closed_kernel_tied
