module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6Rows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for case 6 (n=19, A=6, B=3, C=2, V=4). -/
def case6IsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 10 ∧ m < 5 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (6 + r) * x + (3 + (if mid then 2 * m + 0 else 4 - m)) * y < 19

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (case6IsRow i r m mid x y c f) := by
  unfold case6IsRow
  infer_instance

def case6Branch (mid : Bool) : ℕ := if mid then 0 else 1

def case6GenRowsBlock (bi : ℕ) : List (ℕ × Case6RowKey) :=
  let p := case6BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 3).flatMap fun x =>
      (List.range 5).flatMap fun y =>
        (List.range 5).flatMap fun f =>
          (List.range 10).flatMap fun c =>
            if case6IsRow i r m mid x y c f then
              [(case6BlockIndex i r m,
                ⟨i, case6Branch mid, x, y, c, f⟩)]
            else []

def case6GenRows : List (ℕ × Case6RowKey) :=
  (List.range 100).flatMap case6GenRowsBlock


def case6RowBlockCheck (bi : ℕ) : Bool :=
  decide (case6ActualRowsBlock bi = case6GenRowsBlock bi)

noncomputable def case6ActualBlockRowsOK (bi : ℕ) : Bool :=
  (case6ActualRowsBlock bi).all case6RowOk

def case6ActualBlockKeysOK (bi : ℕ) : Bool :=
  (case6ActualRowsBlock bi).all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst))

/-- B-table batches: at most 28 entries each (236 entries in 9 batches). -/
def case6BBatch (k : ℕ) : List (Case6RowKey × List (ℕ × ℤ)) :=
  case6BTableBatch k

def case6BEntryCheck (e : Case6RowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = case6BSparse e.1)

def case6BBatchCheck (k : ℕ) : Bool :=
  (case6BBatch k).all case6BEntryCheck

def case6BKeyBatch (k : ℕ) : List Case6RowKey :=
  (case6BBatch k).map Prod.fst

def case6BKeyBatchNodup (k : ℕ) : Bool :=
  decide (case6BKeyBatch k).Nodup

end Conjectures.Erdos.P931.FourThree
