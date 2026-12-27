module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4Rows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for case 4 (n=21, A=5, B=4, C=-13, V=5). -/
def case4IsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 12 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (5 + r) * x + (4 + (if mid then 2 * m + 1 else 5 - m)) * y < 21

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (case4IsRow i r m mid x y c f) := by
  unfold case4IsRow
  infer_instance

def case4Branch (mid : Bool) : ℕ := if mid then 0 else 1

def case4GenRowsBlock (bi : ℕ) : List (ℕ × Case4RowKey) :=
  let p := case4BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        (List.range 6).flatMap fun f =>
          (List.range 12).flatMap fun c =>
            if case4IsRow i r m mid x y c f then
              [(case4BlockIndex i r m,
                ⟨i, case4Branch mid, x, y, c, f⟩)]
            else []

def case4GenRows : List (ℕ × Case4RowKey) :=
  (List.range 144).flatMap case4GenRowsBlock


def case4RowBlockCheck (bi : ℕ) : Bool :=
  decide (case4ActualRowsBlock bi = case4GenRowsBlock bi)

noncomputable def case4ActualBlockRowsOK (bi : ℕ) : Bool :=
  (case4ActualRowsBlock bi).all case4RowOk

def case4ActualBlockKeysOK (bi : ℕ) : Bool :=
  (case4ActualRowsBlock bi).all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst))

/-- B-table batches: at most 28 entries each (296 entries in 11 batches). -/
def case4BBatch (k : ℕ) : List (Case4RowKey × List (ℕ × ℤ)) :=
  case4BTableBatch k

def case4BEntryCheck (e : Case4RowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = case4BSparse e.1)

def case4BBatchCheck (k : ℕ) : Bool :=
  (case4BBatch k).all case4BEntryCheck

def case4BKeyBatch (k : ℕ) : List Case4RowKey :=
  (case4BBatch k).map Prod.fst

def case4BKeyBatchNodup (k : ℕ) : Bool :=
  decide (case4BKeyBatch k).Nodup


def case4BoundedRows (bi : ℕ) : List (ℕ × Case4RowKey) :=
  let p := case4BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        boundedBlockRows ((i = 1 ∨ i = 3) ∧ r < 12 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1)
          6 12 21 (fun f => 2 * f + (5 + r) * x + (4 + (if mid then 2 * m + 1 else 5 - m)) * y)
          (fun f c => (case4BlockIndex i r m,
            ⟨i, case4Branch mid, x, y, c, f⟩))

theorem case4BoundedRows_eq (bi : ℕ) : case4GenRowsBlock bi = case4BoundedRows bi := by
  simp only [case4GenRowsBlock, case4BoundedRows, boundedBlockRows_eq, case4IsRow, and_assoc, Nat.add_assoc]

theorem case4BoundedRows_check (bi : ℕ)
    (h : decide (case4ActualRowsBlock bi = case4BoundedRows bi) = true) :
    case4RangeCheck case4RowBlockCheck bi 1 = true := by
  change (case4RowBlockCheck bi && true) = true
  rw [Bool.and_true]
  unfold case4RowBlockCheck
  rw [case4BoundedRows_eq]
  exact h

#print axioms case4BoundedRows_check

end Conjectures.Erdos.P931.FourThree
