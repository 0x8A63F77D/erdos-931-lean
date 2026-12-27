module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3Rows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for case 3 (n=20, A=4, B=5, C=-12, V=5). -/
def case3IsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 11 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (4 + r) * x + (5 + (if mid then 2 * m + 0 else 5 - m)) * y < 20

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (case3IsRow i r m mid x y c f) := by
  unfold case3IsRow
  infer_instance

def case3Branch (mid : Bool) : ℕ := if mid then 0 else 1

def case3GenRowsBlock (bi : ℕ) : List (ℕ × Case3RowKey) :=
  let p := case3BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        (List.range 6).flatMap fun f =>
          (List.range 11).flatMap fun c =>
            if case3IsRow i r m mid x y c f then
              [(case3BlockIndex i r m,
                ⟨i, case3Branch mid, x, y, c, f⟩)]
            else []

def case3GenRows : List (ℕ × Case3RowKey) :=
  (List.range 132).flatMap case3GenRowsBlock

def case3RowBlockStarts : List ℕ := [
  0, 83, 140, 186, 233, 287, 357, 414, 452, 483, 514, 551, 599, 640, 666, 687, 708, 733, 768, 797, 815, 830, 844, 861, 886, 906, 919, 929, 939, 951, 969, 983, 991, 997, 1003, 1012, 1025, 1034, 1039, 1042, 1046, 1052, 1061, 1067, 1069, 1070, 1072, 1076, 1082, 1086, 1087, 1087, 1088, 1090, 1094, 1096, 1096, 1096, 1096, 1097, 1099, 1100, 1100, 1100, 1100, 1100, 1101, 1184, 1241, 1287, 1334, 1388, 1458, 1515, 1553, 1584, 1615, 1652, 1700, 1741, 1767, 1788, 1809, 1834, 1869, 1898, 1916, 1931, 1945, 1962, 1987, 2007, 2020, 2030, 2040, 2052, 2070, 2084, 2092, 2098, 2104, 2113, 2126, 2135, 2140, 2143, 2147, 2153, 2162, 2168, 2170, 2171, 2173, 2177, 2183, 2187, 2188, 2188, 2189, 2191, 2195, 2197, 2197, 2197, 2197, 2198, 2200, 2201, 2201, 2201, 2201, 2201, 2202,
]

def case3RowBlockStart (bi : ℕ) : ℕ := case3RowBlockStarts.getD bi 2202
def case3RowBlockStop (bi : ℕ) : ℕ := case3RowBlockStarts.getD (bi + 1) 2202

def case3RowBlockSlice (bi : ℕ) : List (ℕ × Case3RowKey) :=
  (case3RowAt.drop (case3RowBlockStart bi)).take (case3RowBlockStop bi - case3RowBlockStart bi)

def case3RowBlockCheck (bi : ℕ) : Bool :=
  decide (case3RowBlockSlice bi = case3GenRowsBlock bi)

/-- B-table batches: at most 28 entries each (276 entries in 10 batches). -/
def case3BBatch (k : ℕ) : List (Case3RowKey × List (ℕ × ℤ)) :=
  (case3BTable.drop (28 * k)).take 28

def case3BEntryCheck (e : Case3RowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = case3BSparse e.1)

def case3BBatchCheck (k : ℕ) : Bool :=
  (case3BBatch k).all case3BEntryCheck

def case3BKeyBatch (k : ℕ) : List Case3RowKey :=
  (case3BBatch k).map Prod.fst

def case3BKeyBatchNodup (k : ℕ) : Bool :=
  decide (case3BKeyBatch k).Nodup


def case3BoundedRows (bi : ℕ) : List (ℕ × Case3RowKey) :=
  let p := case3BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        boundedBlockRows ((i = 1 ∨ i = 3) ∧ r < 11 ∧ m < 6 ∧ 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1)
          6 11 20 (fun f => 2 * f + (4 + r) * x + (5 + (if mid then 2 * m + 0 else 5 - m)) * y)
          (fun f c => (case3BlockIndex i r m,
            ⟨i, case3Branch mid, x, y, c, f⟩))

theorem case3BoundedRows_eq (bi : ℕ) : case3GenRowsBlock bi = case3BoundedRows bi := by
  simp only [case3GenRowsBlock, case3BoundedRows, boundedBlockRows_eq, case3IsRow, and_assoc, Nat.add_assoc]

theorem case3BoundedRows_check (bi : ℕ) {xs : List (ℕ × Case3RowKey)}
    (e : case3RowBlockSlice bi = xs)
    (h : decide (xs = case3BoundedRows bi) = true) : case3RowBlockCheck bi = true := by
  unfold case3RowBlockCheck
  rw [e, case3BoundedRows_eq]
  exact h

#print axioms case3BoundedRows_check

end Conjectures.Erdos.P931.FourThree
