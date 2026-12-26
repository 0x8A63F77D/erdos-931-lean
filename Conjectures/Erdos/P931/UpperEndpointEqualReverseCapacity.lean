module
public import Conjectures.Erdos.P931.UpperEndpointEqualReverseGeometry

/-! All shared reverse contributions are counted on the same union
of actual early fibres. The total extra late multiplicity is at most
D, and no late label can double-count any parameter point. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

def allEarly (F : RatFunc ℂ) (n : ℕ) : Finset ℂ :=
  (Finset.range (n+1)).biUnion (markedFibre F)

def sharedLateSet (F G : RatFunc ℂ) (n j : ℕ) : Finset ℂ :=
  (markedFibre G j).filter (fun a=>a∈allEarly F n)

def sharedReverse (F G : RatFunc ℂ) (n j : ℕ) : ℝ :=
  ∑ a∈sharedLateSet F G n j,(markedMultiplicity G j a:ℝ)*lateRho F n a

def fullReverse (F G : RatFunc ℂ) (n j : ℕ) : ℝ :=
  ∑ a∈markedFibre G j,(markedMultiplicity G j a:ℝ)*lateRho F n a

theorem sharedSet_disjoint (F G : RatFunc ℂ) (n : ℕ)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hG : G.denom.natDegree<G.num.natDegree) :
    Set.PairwiseDisjoint (↑(Finset.range (n+1)):Set ℕ) (sharedLateSet F G n) := by
  classical
  intro i hi j hj hij
  change Disjoint (sharedLateSet F G n i) (sharedLateSet F G n j)
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hdisj : Disjoint (markedFibre G i) (markedFibre G j) :=
    allMarkedFibre_disjoint G n hGroots hG hi hj hij
  exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1

theorem sharedSet_union (F G : RatFunc ℂ) (n : ℕ)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j) :
    (Finset.range (n+1)).biUnion (sharedLateSet F G n)=allEarly F n := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp hj).2
  · intro ha
    obtain ⟨i,hi,hia⟩ := Finset.mem_biUnion.mp ha
    have hi' : i≤n := by have := Finset.mem_range.mp hi; omega
    obtain ⟨_,_,j,hj,hja⟩ := hEarly i hi' a hia
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hja,ha⟩⟩

theorem lateRho_earlyBound (F : RatFunc ℂ) (n : ℕ) (hn : 0<n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (a : ℂ) (ha : a∈allEarly F n) : lateRho F n a≤1 := by
  obtain ⟨i,hi,hia⟩ := Finset.mem_biUnion.mp ha
  unfold lateRho
  rw [markedFibre_normalizedValue F i a hia hFroots hF,Complex.natCast_re]
  exact reverseRho_label_bound n i hn (by have := Finset.mem_range.mp hi; omega)

theorem markedMultiplicity_pos_of_mem (G : RatFunc ℂ) (j : ℕ) (a : ℂ)
    (ha : a∈markedFibre G j)
    (hGroots : ∀ b∈G.denom.roots,b=0)
    (hG : G.denom.natDegree<G.num.natDegree) :
    0<markedMultiplicity G j a := by
  have hp : G.num-C (j:ℂ)*G.denom≠0 := by
    rw [ratFunc_denom_eq_X_pow G hGroots,← fibrePolynomial]
    exact fibrePolynomial_nonzero G.num _ hG _
  exact (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha))

theorem sharedReverse_le_degree
    (F G : RatFunc ℂ) (n j : ℕ) (hn : 0<n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree) :
    sharedReverse F G n j≤(G.num.natDegree:ℝ) := by
  unfold sharedReverse
  calc
    _≤∑ a∈sharedLateSet F G n j,(markedMultiplicity G j a:ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact (mul_le_mul_of_nonneg_left
        (lateRho_earlyBound F n hn hFroots hF a (Finset.mem_filter.mp ha).2)
        (by positivity : 0≤(markedMultiplicity G j a:ℝ))).trans_eq (mul_one _)
    _≤∑ a∈markedFibre G j,(markedMultiplicity G j a:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact (Finset.mem_filter.mp ha).1
      · intro a _ _
        positivity
    _=_ := markedMultiplicity_sumReal G j hGroots hG

theorem sharedReverse_total
    (F G : RatFunc ℂ) (n : ℕ) (hn : 0<n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j)
    (hend : (n+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    (∑ j∈Finset.range (n+1),sharedReverse F G n j)≤
      (F.num.natDegree:ℝ)*(((n:ℝ)+1)*((n:ℝ)+2)/(3*(n:ℝ)))+(G.num.natDegree:ℝ) := by
  classical
  let C := sharedLateSet F G n
  let U := allEarly F n
  let I := Finset.range (n+1)
  let M := (F.num.natDegree:ℝ)
  let D := (G.num.natDegree:ℝ)
  have hdisj := sharedSet_disjoint F G n hGroots hG
  have hdisjF := markedFibre_disjoint F n hFroots hF (fun i hi a ha=>(hEarly i hi a ha).1)
  have hUnion := sharedSet_union F G n hEarly
  have hsumReindex (f : ℂ→ℝ) :
      (∑ j∈I,∑ a∈C j,f a)=∑ a∈U,f a := by
    have h := (Finset.sum_biUnion hdisj : (∑ a∈I.biUnion C,f a)=_)
    change I.biUnion C=U at hUnion
    rw [hUnion] at h
    exact h.symm
  have hcardF (i : ℕ) (hi : i∈I) : ((markedFibre F i).card:ℝ)=M :=
    markedFibre_cardReal F i hFroots hF (fun a ha=>(hEarly i
      (by have := Finset.mem_range.mp hi; omega) a ha).2.1)
  have hcard : (∑ j∈I,∑ a∈C j,(1:ℝ))=((n:ℝ)+1)*M := by
    rw [hsumReindex]
    change (∑ a∈(Finset.range (n+1)).biUnion (markedFibre F),(1:ℝ))=_
    rw [Finset.sum_biUnion hdisjF]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    calc
      _=∑ i∈I,M := Finset.sum_congr rfl hcardF
      _=_ := by simp [I]
  have hRho : (∑ j∈I,∑ a∈C j,lateRho F n a)=
      M*(((n:ℝ)+1)*((n:ℝ)+2)/(3*(n:ℝ))) := by
    rw [hsumReindex]
    change (∑ a∈(Finset.range (n+1)).biUnion (markedFibre F),lateRho F n a)=_
    rw [Finset.sum_biUnion hdisjF,← reverseRho_sum n hn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _=∑ a∈markedFibre F i,reverseRho n (i:ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [lateRho,markedFibre_normalizedValue F i a ha hFroots hF,Complex.natCast_re]
      _=_ := by rw [Finset.sum_const,nsmul_eq_mul,hcardF i hi]
  have hmult : (∑ j∈I,∑ a∈C j,(markedMultiplicity G j a:ℝ))≤((n:ℝ)+1)*D := by
    calc
      _≤∑ j∈I,∑ a∈markedFibre G j,(markedMultiplicity G j a:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          exact (Finset.mem_filter.mp ha).1
        · intro a _ _
          positivity
      _=_ := by simp only [markedMultiplicity_sumReal G _ hGroots hG,Finset.sum_const,
          nsmul_eq_mul,I,Finset.card_range,Nat.cast_add,Nat.cast_one,D]
  have hdegR : ((n:ℝ)+1)*D=((n:ℝ)+1)*M+D := by
    change ((n:ℝ)+1)*(G.num.natDegree:ℝ)=((n:ℝ)+1)*(F.num.natDegree:ℝ)+(G.num.natDegree:ℝ)
    exact_mod_cast hend
  calc
    _ ≤∑ j∈I,∑ a∈C j,
        ((markedMultiplicity G j a:ℝ)-1+lateRho F n a) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro a ha
      have hp := markedMultiplicity_pos_of_mem G j a (Finset.mem_filter.mp ha).1 hGroots hG
      have he : (1:ℝ)≤(markedMultiplicity G j a:ℝ) := by exact_mod_cast hp
      have hr := lateRho_earlyBound F n hn hFroots hF a (Finset.mem_filter.mp ha).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hr)]
    _ = (∑ j∈I,∑ a∈C j,(markedMultiplicity G j a:ℝ))-
        (∑ j∈I,∑ a∈C j,(1:ℝ))+(∑ j∈I,∑ a∈C j,lateRho F n a) := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _≤_ := by rw [hcard,hRho]; linarith only [hmult,hdegR]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.sharedReverse_total
#print axioms Conjectures.Erdos.P931.UpperEndpoint.sharedReverse_le_degree
