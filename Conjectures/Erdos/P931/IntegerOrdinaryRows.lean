module
public import Conjectures.Erdos.P931.IntegerFastChecks

@[expose] public section

/-! Use cached natural representatives for the original matrix products.
Each cache is proved equal to all entries of the corresponding matrix.
The input rows, pivot order and kernel vectors are unchanged. -/

namespace Conjectures.Erdos.P931.IntegerOrdinaryRows
open Matrix IntegerFastChecks
noncomputable section
variable {p R N : ℕ}

/-- Entries are stored least significant first, ten bits per coefficient. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x % 1024 :: unpack n (x >>> 10)

def table (A : Matrix (Fin R) (Fin N) (ZMod p)) : List (List ℕ) :=
  (List.finRange R).map fun i => (List.finRange N).map fun j => (A i j).val

theorem table_get (A : Matrix (Fin R) (Fin N) (ZMod p)) (i : Fin R) :
    (table A).getD i.val [] = List.ofFn fun j => (A i j).val := by
  rw [table, ← List.ofFn_eq_map, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact List.ofFn_eq_map.symm

variable [NeZero p]

def inverseCheck (p R : ℕ) (a b : List (List ℕ)) : Bool :=
  (List.finRange R).all fun i =>
    (List.finRange R).all fun j =>
      decide (dotZ (a.getD i.val []) (b.getD j.val []) % p =
        ((1 : Matrix (Fin R) (Fin R) (ZMod p)) i j).val)

theorem inverse_of_check (A B : Matrix (Fin R) (Fin R) (ZMod p))
    {a b : List (List ℕ)} (ha : table A = a) (hb : table Bᵀ = b)
    (h : inverseCheck p R a b = true) : A * B = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  apply ZMod.val_injective p
  rw [val_sum_mul_fin (A i) (fun k => B k j)]
  have hi := List.all_eq_true.mp h i (by simp)
  have hij := of_decide_eq_true (List.all_eq_true.mp hi j (by simp))
  rw [← ha, ← hb, table_get, table_get] at hij
  exact hij

def kernelCheck (R : ℕ) (a : List (List ℕ)) (z : Fin N → ZMod p) : Bool :=
  (List.finRange R).all fun i =>
    decide (dotZ (a.getD i.val []) (List.ofFn fun j => (z j).val) % p = 0)

theorem kernel_of_check (A : Matrix (Fin R) (Fin N) (ZMod p)) (z : Fin N → ZMod p)
    {a : List (List ℕ)} (ha : table A = a)
    (h : kernelCheck R a z = true) : A *ᵥ z = 0 := by
  funext i
  change (∑ j, A i j * z j) = 0
  apply ZMod.val_injective p
  rw [val_sum_mul_fin (A i) z, ZMod.val_zero]
  have hi := of_decide_eq_true (List.all_eq_true.mp h i (by simp))
  rw [← ha, table_get] at hi
  exact hi

end
end Conjectures.Erdos.P931.IntegerOrdinaryRows

#print axioms Conjectures.Erdos.P931.IntegerOrdinaryRows.inverse_of_check
#print axioms Conjectures.Erdos.P931.IntegerOrdinaryRows.kernel_of_check
