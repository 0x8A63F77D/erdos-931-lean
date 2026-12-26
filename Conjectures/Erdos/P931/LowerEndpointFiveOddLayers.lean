module
public import Conjectures.Erdos.P931.LowerEndpointFiveOddSquares
public import Conjectures.Erdos.P931.LowerEndpointGridData
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

theorem fiveOddWeight_length (j i : ℕ) (hj : j≤4) (hi : i<3) :
    (fiveOddWeights j i).length≤5 := by
  interval_cases j <;> interval_cases i <;> decide +kernel

theorem fiveOddP_zero (j i r : ℕ) (hj : j≤4) (hi : i<3) (hr : 5≤r) :
    fiveOddP j i r=0 := by
  unfold fiveOddP
  rw [List.getElem?_eq_none (le_trans (fiveOddWeight_length j i hj hi) hr)]
  rfl

/-- Finite nonzero support suffices even for arbitrarily large multiplicity. -/
theorem fiveOddPrefix_layer (j i e : ℕ) (hj : j≤4) (hi : i<3) :
    fiveOddPrefix j i e =
      ∑ r∈Finset.range 5, if r<e then (fiveOddP j i r:ℚ) else 0 := by
  unfold fiveOddPrefix
  by_cases he : e≤5
  · rw [← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  · have h5 : 5≤e := by omega
    have heq : (∑ r∈Finset.range 5, (fiveOddP j i r:ℚ)) =
        ∑ r∈Finset.range e, (fiveOddP j i r:ℚ) := by
      apply Finset.sum_subset (Finset.range_mono h5)
      intro r hre hr5
      rw [fiveOddP_zero j i r hj hi (by simpa using hr5)]
      norm_num
    rw [← heq]
    apply Finset.sum_congr rfl
    intro r hr
    rw [ite_eq_left (by have := Finset.mem_range.mp hr; omega)]

noncomputable section
open Polynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Actual counts of geometric layers, not arbitrary witness integers. -/
def fiveOddLayer (F G : RatFunc K) (j i r : ℕ) : ℕ :=
  ((endpointSharedCell F G j i).filter (fun a => r<endpointMultiplicity F j a)).card

def fiveOddCounts (F G : RatFunc K) (a : FiveOddIndex) : ℤ :=
  fiveOddLayer F G a.1 a.2.1 a.2.2

omit [CharZero K] in
theorem fiveOddLayer_weight_sum (F G : RatFunc K) :
    (∑ a : FiveOddIndex, (fiveOddWeight a:ℚ)*(fiveOddCounts F G a:ℚ)) =
      endpointSharedSum F G 4 3 (fun j i a=>fiveOddPrefix j i.val (endpointMultiplicity F j a)) := by
  unfold fiveOddWeight fiveOddCounts
  push_cast
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ i : Fin 3, ∑ r : Fin 5,
    (fiveOddP j i.val r.val:ℚ)*(fiveOddLayer F G j i.val r.val:ℚ))]
  unfold endpointSharedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ =>
    (fiveOddP j i.val r:ℚ)*(fiveOddLayer F G j i.val r:ℚ))]
  unfold fiveOddLayer
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp only [Finset.mul_sum,mul_one]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [fiveOddPrefix_layer j i.val _ (by have := Finset.mem_range.mp hj; omega) i.isLt]

end
end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddPrefix_layer
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddLayer_weight_sum
