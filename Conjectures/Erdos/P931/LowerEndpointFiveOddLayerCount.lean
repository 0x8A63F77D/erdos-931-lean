module
public import Conjectures.Erdos.P931.LowerEndpointFiveOddTrace

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

omit [CharZero K] in
/-- Counting multiplicities by the actual layer membership. -/
theorem fiveOddLayer_count (F G : RatFunc K) (j i B : ℕ)
    (hB : ∀ a∈endpointSharedCell F G j i,endpointMultiplicity F j a≤B) :
    (∑ r∈Finset.range B,fiveOddLayer F G j i r) =
      ∑ a∈endpointSharedCell F G j i,endpointMultiplicity F j a := by
  unfold fiveOddLayer
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter,← Finset.card_eq_sum_ones]
  have hp : (Finset.range B).filter (fun r => r<endpointMultiplicity F j a) =
      Finset.range (endpointMultiplicity F j a) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    have := hB a ha
    omega
  rw [hp,Finset.card_range]

omit [CharZero K] in
/-- The first identity in L4: all nonzero geometric layers have total
mass 5M-e0, with e0 the actual exclusive multiplicity (no reflection needed). -/
theorem actualFiveOdd_total_layer_mass (F G : RatFunc K)
    (d : EndpointGridData F G 4 3) :
    (∑ j∈Finset.range 5,∑ i : Fin 3,∑ r∈Finset.range F.num.natDegree,
        fiveOddLayer F G j i.val r) + endpointExclusiveMultiplicity F G 4 3 =
      5*F.num.natDegree := by
  have hrow (j : ℕ) (i : Fin 3) (a : K) (ha : a∈endpointSharedCell F G j i.val) :
      endpointMultiplicity F j a≤F.num.natDegree := by
    have hp : endpointMultiplicity F j a≤
        ∑ t∈endpointSharedCell F G j i.val,endpointMultiplicity F j t :=
      Finset.single_le_sum (fun b _ => Nat.zero_le _) ha
    have hi : (∑ t∈endpointSharedCell F G j i.val,endpointMultiplicity F j t)≤
        ∑ l : Fin 3,∑ t∈endpointSharedCell F G j l.val,endpointMultiplicity F j t :=
      Finset.single_le_sum (f := fun l : Fin 3 => ∑ t∈endpointSharedCell F G j l.val,endpointMultiplicity F j t)
        (fun b _ => Nat.zero_le _) (Finset.mem_univ i)
    have hb := d.row_budget j
    omega
  unfold endpointExclusiveMultiplicity
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j∈Finset.range 5,((∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,
        endpointMultiplicity F j a)+(∑ a∈endpointExclusiveCell F G 3 j,
        endpointMultiplicity F j a)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact fiveOddLayer_count F G j i.val _ (hrow j i)
    _ = _ := by
      simp_rw [d.row_budget]
      simp

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddLayer_count
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFiveOdd_total_layer_mass
