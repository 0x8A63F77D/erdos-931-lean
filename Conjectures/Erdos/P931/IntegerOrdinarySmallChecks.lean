module
public import Conjectures.Erdos.P931.IntegerProjectiveRepresentatives

@[expose] public section

/-!
# Small exact checks reusable across ordinary integer systems

The Boolean row/column checks are proved equivalent to the real
matrix products. Four bounded groups cover all affine representatives
of F_1009 by the usual natural representative, without changing
Lean recursion or heartbeat limits.
-/
namespace Conjectures.Erdos.P931.IntegerOrdinarySmallChecks
open Matrix
noncomputable section

variable {p R N : ℕ}

def inverseCheck (A B : Matrix (Fin R) (Fin R) (ZMod p)) : Bool :=
  (List.finRange R).all fun i =>
    (List.finRange R).all fun j => decide ((A*B) i j=(1:Matrix (Fin R) (Fin R) (ZMod p)) i j)

theorem inverse_of_check (A B : Matrix (Fin R) (Fin R) (ZMod p))
    (h : inverseCheck A B=true) : A*B=1 := by
  ext i j
  have hi : i∈List.finRange R := by simp
  have hj : j∈List.finRange R := by simp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)

def kernelCheck (A : Matrix (Fin R) (Fin N) (ZMod p)) (z : Fin N→ZMod p) : Bool :=
  (List.finRange R).all fun i => decide ((A *ᵥ z) i=0)

theorem kernel_of_check (A : Matrix (Fin R) (Fin N) (ZMod p)) (z : Fin N→ZMod p)
    (h : kernelCheck A z=true) : A *ᵥ z=0 := by
  funext i
  exact of_decide_eq_true (List.all_eq_true.mp h i (by simp))

def blockCheck (f : ZMod 1009→Bool) (b : ℕ) : Bool :=
  (List.range 32).all fun j => f ((32*b+j:ℕ):ZMod 1009)

def groupCheck (f : ZMod 1009→Bool) (g : ℕ) : Bool :=
  (List.range 8).all fun j => blockCheck f (8*g+j)

theorem affine_of_groups (f : ZMod 1009→Bool)
    (h0 : groupCheck f 0=true) (h1 : groupCheck f 1=true)
    (h2 : groupCheck f 2=true) (h3 : groupCheck f 3=true)
    (t : ZMod 1009) : f t=true := by
  let b := t.val/32
  let j := t.val%32
  let g := b/8
  let h := b%8
  have ht : t.val<1009 := ZMod.val_lt t
  have hb : b<32 := by dsimp [b]; omega
  have hg : g<4 := by dsimp [g]; omega
  have hh : h<8 := Nat.mod_lt _ (by decide)
  have hj : j<32 := Nat.mod_lt _ (by decide)
  have eg : groupCheck f g=true := by
    have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 := by omega
    rcases e with e|e|e|e
    · rw [e]; exact h0
    · rw [e]; exact h1
    · rw [e]; exact h2
    · rw [e]; exact h3
  unfold groupCheck at eg
  have eb := List.all_eq_true.mp eg h (List.mem_range.mpr hh)
  have he : 8*g+h=b := Nat.div_add_mod b 8
  rw [he] at eb
  unfold blockCheck at eb
  have ej := List.all_eq_true.mp eb j (List.mem_range.mpr hj)
  have hv : 32*b+j=t.val := Nat.div_add_mod t.val 32
  rw [hv,ZMod.natCast_zmod_val] at ej
  exact ej

end
end Conjectures.Erdos.P931.IntegerOrdinarySmallChecks

#print axioms Conjectures.Erdos.P931.IntegerOrdinarySmallChecks.inverse_of_check
#print axioms Conjectures.Erdos.P931.IntegerOrdinarySmallChecks.kernel_of_check
#print axioms Conjectures.Erdos.P931.IntegerOrdinarySmallChecks.affine_of_groups
