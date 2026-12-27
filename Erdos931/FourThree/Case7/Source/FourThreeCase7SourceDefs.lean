module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7Rows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for case 7 (n=21, A=6, B=3, C=-11, V=5). -/
def case7IsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 12 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (6 + r) * x + (3 + (if mid then 2 * m + 1 else 5 - m)) * y < 21

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (case7IsRow i r m mid x y c f) := by
  unfold case7IsRow
  infer_instance

def case7Branch (mid : Bool) : ℕ := if mid then 0 else 1

def case7GenRowsBlock (bi : ℕ) : List (ℕ × Case7RowKey) :=
  let p := case7BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 3).flatMap fun x =>
      (List.range 5).flatMap fun y =>
        (List.range 6).flatMap fun f =>
          (List.range 12).flatMap fun c =>
            if case7IsRow i r m mid x y c f then
              [(case7BlockIndex i r m,
                ⟨i, case7Branch mid, x, y, c, f⟩)]
            else []

def case7GenRows : List (ℕ × Case7RowKey) :=
  (List.range 144).flatMap case7GenRowsBlock


def case7RowBlockCheck (bi : ℕ) : Bool :=
  decide (case7ActualRowsBlock bi = case7GenRowsBlock bi)

noncomputable def case7ActualBlockRowsOK (bi : ℕ) : Bool :=
  (case7ActualRowsBlock bi).all case7RowOk

def case7ActualBlockKeysOK (bi : ℕ) : Bool :=
  (case7ActualRowsBlock bi).all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst))

/-- B-table batches: at most 28 entries each (320 entries in 12 batches). -/
def case7BBatch (k : ℕ) : List (Case7RowKey × List (ℕ × ℤ)) :=
  case7BTableBatch k

def case7BEntryCheck (e : Case7RowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = case7BSparse e.1)

def case7BBatchCheck (k : ℕ) : Bool :=
  (case7BBatch k).all case7BEntryCheck

def case7BKeyBatch (k : ℕ) : List Case7RowKey :=
  (case7BBatch k).map Prod.fst

def case7BKeyBatchNodup (k : ℕ) : Bool :=
  decide (case7BKeyBatch k).Nodup


def case7BoundedRows (bi : ℕ) : List (ℕ × Case7RowKey) :=
  let p := case7BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 3).flatMap fun x =>
      (List.range 5).flatMap fun y =>
        boundedBlockRows ((i = 1 ∨ i = 3) ∧ r < 12 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1)
          6 12 21 (fun f => 2 * f + (6 + r) * x + (3 + (if mid then 2 * m + 1 else 5 - m)) * y)
          (fun f c => (case7BlockIndex i r m,
            ⟨i, case7Branch mid, x, y, c, f⟩))

theorem case7BoundedRows_eq (bi : ℕ) : case7GenRowsBlock bi = case7BoundedRows bi := by
  simp only [case7GenRowsBlock, case7BoundedRows, boundedBlockRows_eq, case7IsRow, and_assoc, Nat.add_assoc]

theorem case7BoundedRows_check (bi : ℕ)
    (h : decide (case7ActualRowsBlock bi = case7BoundedRows bi) = true) :
    case7RangeCheck case7RowBlockCheck bi 1 = true := by
  change (case7RowBlockCheck bi && true) = true
  rw [Bool.and_true]
  unfold case7RowBlockCheck
  rw [case7BoundedRows_eq]
  exact h

#print axioms case7BoundedRows_check

end Conjectures.Erdos.P931.FourThree
