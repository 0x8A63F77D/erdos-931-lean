module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerOrdinarySmallChecks
noncomputable section

def permCheck {N : ℕ} (f : Fin N→Fin N) : Bool :=
  (List.finRange N).all fun i =>
    (List.finRange N).all fun j => decide (f i=f j ↔ i=j)

theorem injective_of_permCheck {N : ℕ} (f : Fin N→Fin N) (h : permCheck f=true) :
    Function.Injective f := by
  intro i j hij
  have hi : i∈List.finRange N := by simp
  have hj : j∈List.finRange N := by simp
  have h1 := List.all_eq_true.mp h i hi
  have h2 := List.all_eq_true.mp h1 j hj
  exact (of_decide_eq_true h2).mp hij

theorem bijective_of_permCheck {N : ℕ} (f : Fin N→Fin N) (h : permCheck f=true) :
    Function.Bijective f :=
  Finite.injective_iff_bijective.mp (injective_of_permCheck f h)

def equivOfPerm {N : ℕ} (f : Fin N→Fin N) (h : permCheck f=true) : Fin N ≃ Fin N :=
  Equiv.ofBijective f (bijective_of_permCheck f h)

end
end Conjectures.Erdos.P931.IntegerOrdinarySmallChecks

#print axioms Conjectures.Erdos.P931.IntegerOrdinarySmallChecks.injective_of_permCheck
#print axioms Conjectures.Erdos.P931.IntegerOrdinarySmallChecks.bijective_of_permCheck
#print axioms Conjectures.Erdos.P931.IntegerOrdinarySmallChecks.equivOfPerm
