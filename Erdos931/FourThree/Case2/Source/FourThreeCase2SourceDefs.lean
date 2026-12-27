module
public import Erdos931.FourThree.Case2.Row.FourThreeCase2Rows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for case 2 (n=16, A=3, B=4, C=-8, V=6). -/
def case2IsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 9 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (3 + r) * x + (4 + (if mid then 2 * m + 0 else 6 - m)) * y < 16

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (case2IsRow i r m mid x y c f) := by
  unfold case2IsRow
  infer_instance

def case2Branch (mid : Bool) : ℕ := if mid then 0 else 1

def case2GenRowsBlock (bi : ℕ) : List (ℕ × Case2RowKey) :=
  let p := case2BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        (List.range 5).flatMap fun f =>
          (List.range 9).flatMap fun c =>
            if case2IsRow i r m mid x y c f then
              [(case2BlockIndex i r m,
                ⟨i, case2Branch mid, x, y, c, f⟩)]
            else []

def case2GenRows : List (ℕ × Case2RowKey) :=
  (List.range 126).flatMap case2GenRowsBlock

def case2RowBlockStarts : List ℕ := [
  0, 55, 86, 108, 128, 153, 188, 239, 273, 291, 303, 315, 329, 351, 383, 406, 417, 425, 432, 441, 455, 477, 491, 498, 502, 506, 512, 521, 535, 545, 549, 551, 553, 557, 563, 573, 579, 581, 581, 582, 584, 588, 594, 598, 599, 599, 599, 600, 602, 606, 608, 608, 608, 608, 608, 609, 611, 612, 612, 612, 612, 612, 612, 613, 668, 699, 721, 741, 766, 801, 852, 886, 904, 916, 928, 942, 964, 996, 1019, 1030, 1038, 1045, 1054, 1068, 1090, 1104, 1111, 1115, 1119, 1125, 1134, 1148, 1158, 1162, 1164, 1166, 1170, 1176, 1186, 1192, 1194, 1194, 1195, 1197, 1201, 1207, 1211, 1212, 1212, 1212, 1213, 1215, 1219, 1221, 1221, 1221, 1221, 1221, 1222, 1224, 1225, 1225, 1225, 1225, 1225, 1225, 1226,
]

def case2RowBlockStart (bi : ℕ) : ℕ := case2RowBlockStarts.getD bi 1226
def case2RowBlockStop (bi : ℕ) : ℕ := case2RowBlockStarts.getD (bi + 1) 1226

def case2RowBlockSlice (bi : ℕ) : List (ℕ × Case2RowKey) :=
  (case2RowAt.drop (case2RowBlockStart bi)).take (case2RowBlockStop bi - case2RowBlockStart bi)

def case2RowBlockCheck (bi : ℕ) : Bool :=
  decide (case2RowBlockSlice bi = case2GenRowsBlock bi)

/-- B-table batches: at most 28 entries each (204 entries in 8 batches). -/
def case2BBatch (k : ℕ) : List (Case2RowKey × List (ℕ × ℤ)) :=
  (case2BTable.drop (28 * k)).take 28

def case2BEntryCheck (e : Case2RowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = case2BSparse e.1)

def case2BBatchCheck (k : ℕ) : Bool :=
  (case2BBatch k).all case2BEntryCheck

def case2BKeyBatch (k : ℕ) : List Case2RowKey :=
  (case2BBatch k).map Prod.fst

def case2BKeyBatchNodup (k : ℕ) : Bool :=
  decide (case2BKeyBatch k).Nodup


def case2BoundedRows (bi : ℕ) : List (ℕ × Case2RowKey) :=
  let p := case2BlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        boundedBlockRows ((i = 1 ∨ i = 3) ∧ r < 9 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1)
          5 9 16 (fun f => 2 * f + (3 + r) * x + (4 + (if mid then 2 * m + 0 else 6 - m)) * y)
          (fun f c => (case2BlockIndex i r m,
            ⟨i, case2Branch mid, x, y, c, f⟩))

theorem case2BoundedRows_eq (bi : ℕ) : case2GenRowsBlock bi = case2BoundedRows bi := by
  simp only [case2GenRowsBlock, case2BoundedRows, boundedBlockRows_eq, case2IsRow, and_assoc, Nat.add_assoc]

theorem case2BoundedRows_check (bi : ℕ) {xs : List (ℕ × Case2RowKey)}
    (e : case2RowBlockSlice bi = xs)
    (h : decide (xs = case2BoundedRows bi) = true) : case2RowBlockCheck bi = true := by
  unfold case2RowBlockCheck
  rw [e, case2BoundedRows_eq]
  exact h

#print axioms case2BoundedRows_check

end Conjectures.Erdos.P931.FourThree
