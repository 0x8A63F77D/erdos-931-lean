module
public import Conjectures.Erdos.P931.LowerEndpointFiveOddLayerCount

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

/-- Layer square counting, written as actual ordered pairs with their minimum
multiplicity. Truncation can only decrease the collision budget. -/
theorem layer_square_le_pair_weight {α : Type*} [DecidableEq α]
    (s : Finset α) (e : α→ℕ) (B : ℕ) :
    (∑ r∈Finset.range B, ((s.filter (fun a=>r<e a)).card)^2)≤
      ∑ a∈s,∑ b∈s,min (e a) (e b) := by
  have h (r : ℕ) :
      ((s.filter (fun a=>r<e a)).card)^2 =
        ∑ a∈s,∑ b∈s, if r<min (e a) (e b) then 1 else 0 := by
    rw [pow_two,Finset.card_eq_sum_ones,Finset.sum_mul]
    simp only [Finset.mul_sum,one_mul]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : r<e a
    · rw [ite_eq_left ha,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      simp [lt_min_iff,ha]
    · rw [ite_eq_right ha]
      symm
      apply Finset.sum_eq_zero
      intro b _
      simp [lt_min_iff,ha]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.sum_filter,← Finset.card_eq_sum_ones]
  have hs : (Finset.range B).filter (fun r=>r<min (e a) (e b)) ⊆ Finset.range (min (e a) (e b)) := by
    intro r hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  exact (Finset.card_le_card hs).trans_eq (Finset.card_range _)

/-- The diagonal part of the pair weight is the ordinary fibre multiplicity;
only distinct ordered pairs consume the remaining discriminant budget. -/
theorem pair_weight_eq_diagonal_add {α : Type*} [DecidableEq α]
    (s : Finset α) (e : α→ℕ) :
    (∑ a∈s,∑ b∈s,min (e a) (e b)) =
      (∑ a∈s,e a)+(∑ a∈s,∑ b∈s.erase a,min (e a) (e b)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [add_comm]
  simpa only [min_self] using (Finset.sum_erase_add s (fun b => min (e a) (e b)) ha).symm

/-- Literal weighted collision count on the shared marked cells. -/
@[expose] def fiveCollision (F G : RatFunc ℂ) : ℕ :=
  ∑ j∈Finset.range 5,∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,
    ∑ b∈(endpointSharedCell F G j i.val).erase a,
      min (endpointMultiplicity F j a) (endpointMultiplicity F j b)

theorem fiveSquare_le_collision_add_mass (F G : RatFunc ℂ)
    (d : EndpointGridData F G 4 3) :
    (∑ a : FiveOddIndex,(fiveOddCounts F G a)^2)+
      (endpointExclusiveMultiplicity F G 4 3:ℤ) ≤
      5*(F.num.natDegree:ℤ)+(fiveCollision F G:ℤ) := by
  have h (j i : ℕ) :
      ∑ r∈Finset.range 5,(fiveOddLayer F G j i r)^2≤
        (∑ a∈endpointSharedCell F G j i,endpointMultiplicity F j a)+
          ∑ a∈endpointSharedCell F G j i,∑ b∈(endpointSharedCell F G j i).erase a,
            min (endpointMultiplicity F j a) (endpointMultiplicity F j b) := by
    rw [← pair_weight_eq_diagonal_add]
    exact layer_square_le_pair_weight _ _ _
  have hsum : (∑ j∈Finset.range 5,∑ i : Fin 3,∑ r∈Finset.range 5,(fiveOddLayer F G j i.val r)^2)≤
      (∑ j∈Finset.range 5,∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,endpointMultiplicity F j a)+fiveCollision F G := by
    unfold fiveCollision
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun i _=>by simpa only [Finset.sum_add_distrib] using h j i.val))
  have hmass : (∑ j∈Finset.range 5,∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,endpointMultiplicity F j a)+
      endpointExclusiveMultiplicity F G 4 3=5*F.num.natDegree := by
    unfold endpointExclusiveMultiplicity
    rw [← Finset.sum_add_distrib]
    simp_rw [d.row_budget]
    simp
  have hnat : (∑ a : FiveOddIndex,(fiveOddLayer F G a.1 a.2.1 a.2.2)^2)+
      endpointExclusiveMultiplicity F G 4 3≤5*F.num.natDegree+fiveCollision F G := by
    simp only [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>∑ i : Fin 3,∑ r : Fin 5,(fiveOddLayer F G j i.val r.val)^2)]
    have heq : (∑ j∈Finset.range 5,∑ i : Fin 3,∑ r : Fin 5,(fiveOddLayer F G j i.val r.val)^2)=
        ∑ j∈Finset.range 5,∑ i : Fin 3,∑ r∈Finset.range 5,(fiveOddLayer F G j i.val r)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact Fin.sum_univ_eq_sum_range (fun r : ℕ=>(fiveOddLayer F G j i.val r)^2) 5
    rw [heq]
    omega
  unfold fiveOddCounts
  exact_mod_cast hnat

/-- Arithmetic of the exact projective intersection/discriminant budget.
The remaining geometric goal is solely the distinct-pair inequality. -/
theorem fiveL4_of_collision_budget (F G : RatFunc ℂ) (d : EndpointGridData F G 4 3)
    (hpos : 0<endpointExclusiveMultiplicity F G 4 3)
    (hcollision : 3*(fiveCollision F G:ℤ)≤
      4*(F.num.natDegree:ℤ)^2-8*(F.num.natDegree:ℤ)+6) :
    3*(∑ a : FiveOddIndex,(fiveOddCounts F G a)^2)≤
      4*(F.num.natDegree:ℤ)^2+7*(F.num.natDegree:ℤ)+3 := by
  have h := fiveSquare_le_collision_add_mass F G d
  have he : (1:ℤ)≤endpointExclusiveMultiplicity F G 4 3 := by exact_mod_cast hpos
  linarith only [h,hcollision,he]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.layer_square_le_pair_weight
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveSquare_le_collision_add_mass
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveL4_of_collision_budget
