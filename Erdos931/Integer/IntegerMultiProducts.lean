module
public import Erdos931.Integer.IntegerPackedChecks

@[expose] public section

/-! Each packed row check simultaneously proves all the original kernel-vector
checks for that row. The vectors stay in their original list order. -/
namespace Conjectures.Erdos.P931.IntegerMultiProducts
open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks IntegerPackedChecks
noncomputable section

def rowOK {n : Nat} (k l : Nat) (cs : List (Col n)) (z : List Nat) (rs : RowSpec) : Bool :=
  Nat.beq (dotSpecRow (intMod1009 (labelZ k rs.i)) (intMod1009 (labelZ l rs.j))
    (tagModNat k rs.i) (tagModNat l rs.j) rs cs z % 1009) 0

def smallBin (u r b : Nat) : Nat := Nat.mul (binCoeff u r) (Nat.pow b (Nat.sub u r))

def term {n : Nat} (i j a b : Nat) (rs : RowSpec) (m : Col n) : Nat :=
  if rs.x = 0 then
    if m.s = rs.t then Nat.mod (Nat.mul (smallBin m.u rs.r i) (smallBin m.v rs.d j)) 1009 else 0
  else
    if m.s < rs.t then 0
    else Nat.mod (Nat.mul (Nat.mul (smallBin m.u rs.r i) (smallBin m.v rs.d j))
      (Nat.mul (binCoeff m.s rs.t) (Nat.mul (Nat.pow (Nat.mul rs.y a) (Nat.sub m.s rs.t))
         (Nat.pow (Nat.mul rs.x b) (Nat.sub n m.s))))) 1009

def total {n : Nat} (i j a b : Nat) (rs : RowSpec) : List (Col n) → List Nat → Nat
  | c :: cs, z :: zs => Nat.add (Nat.mul (term i j a b rs c) z) (total i j a b rs cs zs)
  | _, _ => 0

private theorem total_eq {n : Nat} (i j a b : Nat) (rs : RowSpec) (cs : List (Col n)) (zs : List Nat) :
    total i j a b rs cs zs = dot (quickEntry i j a b rs) cs zs := by
  induction cs generalizing zs with
  | nil => cases zs <;> rfl
  | cons c cs ih =>
    cases zs with
    | nil => rfl
    | cons z zs => rw [total, dot, ih]; rfl

def check {n : Nat} (k l count : Nat) (cs : List (Col n)) (p : List Nat) (rs : RowSpec) : Bool :=
  digitsOK count (total (intMod1009 (labelZ k rs.i)) (intMod1009 (labelZ l rs.j))
    (tagModNat k rs.i) (tagModNat l rs.j) rs cs p)

theorem block {n N : Nat} {α : Type} (k l : Nat) (cs : List (Col n)) (p : List Nat)
    (zs : List (List Nat)) (xs : List α) (f : α → RowSpec)
    (hn : n < 65536) (hN : N ≤ 1000) (hl : cs.length = N)
    (hc : (cs.all fun m => decide (m.u < 65536 ∧ m.v < 65536)) = true)
    (hv : (zs.all fun z => Nat.beq z.length N && z.all (fun x => decide (x < 1009))) = true)
    (hp : encode N zs = p)
    (h : (xs.all fun x => check k l zs.length cs p (f x)) = true)
    (j : Nat) (hj : j < zs.length) :
    (xs.all fun x => rowOK k l cs zs[j] (f x)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [check, total_eq] at h
  exact Nat.beq_eq.mpr (packed_sound k l cs p zs (f x) hn hN hl hc hv hp
    (List.all_eq_true.mp h x hx) _ (List.getElem_mem hj))

end
end Conjectures.Erdos.P931.IntegerMultiProducts

#print axioms Conjectures.Erdos.P931.IntegerMultiProducts.block
