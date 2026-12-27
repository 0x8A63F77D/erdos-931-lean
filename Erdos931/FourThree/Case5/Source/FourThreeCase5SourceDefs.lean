module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5Rows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for case 5 (n=18, A=4, B=3, C=-12, V=6). -/
def case5IsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 11 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (4 + r) * x + (3 + (if mid then 2 * m + 0 else 6 - m)) * y < 18

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (case5IsRow i r m mid x y c f) := by
  unfold case5IsRow
  infer_instance

def case5Branch (mid : Bool) : ℕ := if mid then 0 else 1

def case5GenRowsBlock (bi : ℕ) : List (ℕ × Case5RowKey) :=
  let p := case5BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 5).flatMap fun y =>
        (List.range 6).flatMap fun f =>
          (List.range 11).flatMap fun c =>
            if case5IsRow i r m mid x y c f then
              [(case5BlockIndex i r m,
                ⟨i, case5Branch mid, x, y, c, f⟩)]
            else []

def case5GenRows : List (ℕ × Case5RowKey) :=
  (List.range 154).flatMap case5GenRowsBlock


def case5RowBlockCheck (bi : ℕ) : Bool :=
  decide (case5ActualRowsBlock bi = case5GenRowsBlock bi)

noncomputable def case5ActualBlockRowsOK (bi : ℕ) : Bool :=
  (case5ActualRowsBlock bi).all case5RowOk

def case5ActualBlockKeysOK (bi : ℕ) : Bool :=
  (case5ActualRowsBlock bi).all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst))

/-- B-table batches: at most 28 entries each (352 entries in 13 batches). -/
def case5BBatch (k : ℕ) : List (Case5RowKey × List (ℕ × ℤ)) :=
  case5BTableBatch k

def case5BEntryCheck (e : Case5RowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = case5BSparse e.1)

def case5BBatchCheck (k : ℕ) : Bool :=
  (case5BBatch k).all case5BEntryCheck

def case5BKeyBatch (k : ℕ) : List Case5RowKey :=
  (case5BBatch k).map Prod.fst

def case5BKeyBatchNodup (k : ℕ) : Bool :=
  decide (case5BKeyBatch k).Nodup


def case5BoundedRows (bi : ℕ) : List (ℕ × Case5RowKey) :=
  let p := case5BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 5).flatMap fun y =>
        boundedBlockRows ((i = 1 ∨ i = 3) ∧ r < 11 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1)
          6 11 18 (fun f => 2 * f + (4 + r) * x + (3 + (if mid then 2 * m + 0 else 6 - m)) * y)
          (fun f c => (case5BlockIndex i r m,
            ⟨i, case5Branch mid, x, y, c, f⟩))

theorem case5BoundedRows_eq (bi : ℕ) : case5GenRowsBlock bi = case5BoundedRows bi := by
  simp only [case5GenRowsBlock, case5BoundedRows, boundedBlockRows_eq, case5IsRow, and_assoc, Nat.add_assoc]

theorem case5BoundedRows_check (bi : ℕ)
    (h : decide (case5ActualRowsBlock bi = case5BoundedRows bi) = true) :
    case5RangeCheck case5RowBlockCheck bi 1 = true := by
  change (case5RowBlockCheck bi && true) = true
  rw [Bool.and_true]
  unfold case5RowBlockCheck
  rw [case5BoundedRows_eq]
  exact h

#print axioms case5BoundedRows_check

end Conjectures.Erdos.P931.FourThree
