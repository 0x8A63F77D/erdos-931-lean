module
public import Erdos931.Integer.IntegerDense
public import Erdos931.Integer.Ordinary.IntegerOrdinaryRows

@[expose] public section

/-! Check the original modular products as dense tables of natural representatives.
One table check covers every original kernel vector of a given matrix. -/
namespace Conjectures.Erdos.P931.IntegerOrdinaryProducts

open Matrix IntegerFastChecks IntegerOrdinaryRows
noncomputable section
variable {R N : ℕ}

private theorem table_length (A : Matrix (Fin R) (Fin N) (ZMod 1009)) :
    (table A).length = R := by simp [table]

def checkInverse (A B : Matrix (Fin R) (Fin R) (ZMod 1009)) : Bool :=
  (table Bᵀ).all IntegerDense.bound &&
    IntegerDense.inv (IntegerDense.encode (table Bᵀ)) (table A) 0

theorem inverse (A B : Matrix (Fin R) (Fin R) (ZMod 1009))
    (h : checkInverse A B = true) : A * B = 1 := by
  have hc := IntegerDense.full_inv (cs := table Bᵀ) (rs := table A) h
  ext i j
  have hd := checkInvChunk_sound _ _ _ hc i.val (by rw [table_length]; exact i.isLt)
    j.val (by rw [table_length]; exact j.isLt)
  rw [table_get, table_get, Nat.zero_add] at hd
  rw [Matrix.mul_apply]
  apply ZMod.val_injective 1009
  rw [val_sum_mul_fin (A i) (fun k => B k j), IntegerDense.dotZ_eq_dotNat]
  change dotNat (List.ofFn fun k => (A i k).val) (List.ofFn fun k => (Bᵀ j k).val) % 1009 = _
  rw [hd, Matrix.one_apply]
  by_cases e : i = j
  · subst j; simp; rfl
  · simp [e, show j.val ≠ i.val from fun he => e (Fin.ext he.symm)]

def entries (z : Fin N → ZMod 1009) : List ℕ :=
  (List.finRange N).map fun i => (z i).val

def checkKernels (A : Matrix (Fin R) (Fin N) (ZMod 1009))
    (zs : List (Fin N → ZMod 1009)) : Bool :=
  (table A).all IntegerDense.bound &&
    IntegerDense.kernel (IntegerDense.encode (table A)) (zs.map entries)

theorem kernels (A : Matrix (Fin R) (Fin N) (ZMod 1009))
    (zs : List (Fin N → ZMod 1009)) (h : checkKernels A zs = true) :
    ∀ z ∈ zs, A *ᵥ z = 0 := by
  have hc := IntegerDense.full_kernel (cs := table A) (rs := zs.map entries) h
  intro z hz
  have hv := List.all_eq_true.mp hc (entries z) (List.mem_map_of_mem hz)
  funext i
  have hi : (table A).getD i.val [] ∈ table A := by
    rw [List.getD_eq_getElem _ _ (by rw [table_length]; exact i.isLt)]
    exact List.getElem_mem _
  have hd := Nat.beq_eq.mp (List.all_eq_true.mp hv _ hi)
  rw [table_get, entries, ← List.ofFn_eq_map] at hd
  change (∑ j, A i j * z j) = 0
  apply ZMod.val_injective 1009
  rw [val_sum_mul_fin (A i) z, IntegerDense.dotZ_eq_dotNat, ZMod.val_zero]
  exact hd

theorem kernelAt {A : Matrix (Fin R) (Fin N) (ZMod 1009)}
    {zs : List (Fin N → ZMod 1009)} (h : ∀ z ∈ zs, A *ᵥ z = 0)
    (i : Nat) (hi : i < zs.length) : A *ᵥ zs[i] = 0 :=
  h _ (List.getElem_mem hi)

end
end Conjectures.Erdos.P931.IntegerOrdinaryProducts

#print axioms Conjectures.Erdos.P931.IntegerOrdinaryProducts.inverse
#print axioms Conjectures.Erdos.P931.IntegerOrdinaryProducts.kernels
#print axioms Conjectures.Erdos.P931.IntegerOrdinaryProducts.kernelAt
