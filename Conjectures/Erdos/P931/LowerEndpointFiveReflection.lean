module
public import Conjectures.Erdos.P931.LowerEndpointFiveOddLayerCount
public import Conjectures.Erdos.P931.LowerEndpointFiveEvenClosure

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace UpperEndpoint
open scoped BigOperators

/-- The reflected early polynomial in the chart with an exclusive point at zero. -/
def fiveReflect (F : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (C 4-F.num)

theorem fiveReflect_den (F : RatFunc ℂ) : (fiveReflect F).denom=1 :=
  RatFunc.denom_algebraMap _

theorem fiveReflect_num (F : RatFunc ℂ) : (fiveReflect F).num=C 4-F.num :=
  RatFunc.num_algebraMap _

theorem fiveReflect_degree (F : RatFunc ℂ) :
    (fiveReflect F).num.natDegree=F.num.natDegree := by
  rw [fiveReflect_num,show C (4:ℂ)-F.num=-(F.num-C 4) by ring,
    natDegree_neg,natDegree_sub_C]

theorem fiveReflect_fibre (F : RatFunc ℂ) (hden : F.denom=1)
    (j : ℕ) (hj : j≤4) :
    ((fiveReflect F).num-C (j:ℂ)*(fiveReflect F).denom).roots=
      (F.num-C ((4-j:ℕ):ℂ)*F.denom).roots := by
  rw [fiveReflect_num,fiveReflect_den,hden,mul_one,mul_one]
  have hc : ((4-j:ℕ):ℂ)=4-(j:ℂ) := by
    rw [Nat.cast_sub hj]
    norm_num
  rw [hc,map_sub,show C (4:ℂ)-F.num-C (j:ℂ)=-(F.num-(C 4-C (j:ℂ))) by ring,roots_neg]

theorem fiveReflect_cell (F G : RatFunc ℂ) (hden : F.denom=1)
    (j i : ℕ) (hj : j≤4) :
    endpointSharedCell (fiveReflect F) G j i=endpointSharedCell F G (4-j) i := by
  simp only [endpointSharedCell,fiveReflect_fibre F hden j hj]

theorem fiveReflect_exclusive (F G : RatFunc ℂ) (hden : F.denom=1)
    (j : ℕ) (hj : j≤4) :
    endpointExclusiveCell (fiveReflect F) G 3 j=
      endpointExclusiveCell F G 3 (4-j) := by
  simp only [endpointExclusiveCell,fiveReflect_fibre F hden j hj]

theorem fiveReflect_mult (F : RatFunc ℂ) (hden : F.denom=1)
    (j : ℕ) (hj : j≤4) (a : ℂ) :
    endpointMultiplicity (fiveReflect F) j a=endpointMultiplicity F (4-j) a := by
  unfold endpointMultiplicity
  rw [← count_roots,← count_roots,fiveReflect_fibre F hden j hj]

theorem fiveReflect_layer (F G : RatFunc ℂ) (hden : F.denom=1)
    (j i r : ℕ) (hj : j≤4) :
    fiveOddLayer (fiveReflect F) G j i r=fiveOddLayer F G (4-j) i r := by
  simp only [fiveOddLayer,fiveReflect_cell F G hden j i hj,
    fiveReflect_mult F hden j hj]

/-- A genuine odd exclusive point forces the polynomial mode. -/
theorem fiveExclusive_polynomial
    (F G : RatFunc ℂ) (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (_hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (d : EndpointGridData F G 4 3) (j : ℕ) (hj : j≤4)
    (a : ℂ) (ha : a∈endpointExclusiveCell F G 3 j) :
    F.denom=1 ∧ G.denom=1 := by
  have hzero := d.exclusive_at_zero j hj a ha
  subst a
  have hFd0 : F.denom.natDegree=0 := by
    by_contra! hn
    have hroot : (0:ℂ)∈(fibrePolynomial F.num F.denom.natDegree (j:ℂ)).roots := by
      rw [fibrePolynomial,← ratFunc_denom_eq_X_pow F hFroots]
      exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    exact (fibre_root_nonzero F.num F.denom.natDegree
      (ratFunc_num_constant_ne_zero F hFroots (Nat.pos_of_ne_zero hn)) (Nat.pos_of_ne_zero hn) (j:ℂ) 0 hroot) rfl
  have hGd0 : G.denom.natDegree=0 := by
    rcases hmode with ⟨_,h⟩|⟨h,_⟩
    · exact h
    · omega
  exact ⟨by rw [ratFunc_denom_eq_X_pow F hFroots,hFd0,pow_zero],
    by rw [ratFunc_denom_eq_X_pow G hGroots,hGd0,pow_zero]⟩

theorem fiveExclusive_label_unique (F G : RatFunc ℂ)
    (hden : F.denom=1) (hF : F.denom.natDegree<F.num.natDegree)
    (d : EndpointGridData F G 4 3) (j k : ℕ) (hj : j≤4) (hk : k≤4)
    (a b : ℂ) (ha : a∈endpointExclusiveCell F G 3 j)
    (hb : b∈endpointExclusiveCell F G 3 k) : j=k := by
  have ha0 := d.exclusive_at_zero j hj a ha
  have hb0 := d.exclusive_at_zero k hk b hb
  subst a
  subst b
  have hne (r : ℕ) : F.num-C (r:ℂ)*F.denom≠0 := by
    rw [hden,mul_one]
    intro he
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
    rw [natDegree_C] at hd
    rw [hden,natDegree_one] at hF
    omega
  have hjr := (mem_roots (hne j)).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
  have hkr := (mem_roots (hne k)).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
  simp only [IsRoot,hden,mul_one,eval_sub,eval_C] at hjr hkr
  exact Nat.cast_injective ((sub_eq_zero.mp hjr).symm.trans (sub_eq_zero.mp hkr))

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveReflect_layer
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveExclusive_polynomial
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveExclusive_label_unique
