module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

/-! # Linear traversal of column margins for exact grid witnesses -/
namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix
noncomputable section
variable {n : ℕ}

def checkWeights (k l A B : ℕ) (a b : ℚ) (cs : List (Term n)) (top : Term n) : Bool :=
  decide (AffineCertificate a b (marginF k l A top.col) (marginG k l B top.col)) &&
    cs.all fun c => decide (AffineCertificate a b
      (eWeight k l top.col - eWeight k l c.col : ℤ)
      (hWeight k l top.col - hWeight k l c.col : ℤ))

theorem weights (k l A B : ℕ) (a b : ℚ) (cs : List (Term n)) (top : Term n)
    (h : checkWeights k l A B a b cs top = true) :
    WeightCertificate k l A B a b (cols cs) top.col := by
  obtain ⟨ht,hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ht, fun i =>
    of_decide_eq_true (List.all_eq_true.mp hc _ (cs.get_mem i))⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.weights
