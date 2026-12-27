module
public import Erdos931.FourThree.First.Row.FourThreeFirstRows

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- The row predicate for the first 4+3 matrix.  `mid = true` is `j=0`,
`d=2m+1`, `y'=-2y`; `mid = false` is `j=2`, `d=6-m`, `y'=y`. -/
def firstIsRow (i r m : ℕ) (mid : Bool) (x y c f : ℕ) : Prop :=
  (i = 1 ∨ i = 3) ∧ r < 9 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧
  Nat.gcd x y = 1 ∧
  c + 2 * f + (2 + r) * x + (4 + (if mid then 2 * m + 1 else 6 - m)) * y < 15

instance (i r m : ℕ) (mid : Bool) (x y c f : ℕ) :
    Decidable (firstIsRow i r m mid x y c f) := by
  unfold firstIsRow
  infer_instance

def firstBranch (mid : Bool) : ℕ := if mid then 0 else 1


/-- The blockwise form of the original enumeration: block `bi` fixes `(i,r,m)` via `firstBlockParam` and then runs exactly the original inner flatMaps. -/
def firstGenRowsBlock (bi : ℕ) : List (ℕ × FirstRowKey) :=
  let p := firstBlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 6).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        (List.range 5).flatMap fun f =>
          (List.range 9).flatMap fun c =>
            if firstIsRow i r m mid x y c f then
              [(firstBlockIndex i r m,
                ⟨i, firstBranch mid, x, y, c, f⟩)]
            else []

/-- The same formula, now indexed by the 126 blocks in their original order. -/
def firstGenRows : List (ℕ × FirstRowKey) :=
  (List.range 126).flatMap firstGenRowsBlock

/-- Cumulative literal row offsets for the 126 blocks: block `bi` owns rows
`[firstRowBlockStarts[bi], firstRowBlockStarts[bi+1])` of `firstRowAt`. -/
def firstRowBlockStarts : List ℕ := [
  0, 49, 77, 99, 121, 152, 196, 262, 289, 304, 315, 327, 343, 368, 405, 421, 429, 435, 441, 451, 466, 490, 499, 504, 507, 511, 517, 526, 541, 547, 549, 550, 552, 556, 562, 572, 576, 577, 577, 578, 580, 584, 590, 592, 592, 592, 592, 593, 595, 599, 600, 600, 600, 600, 600, 601, 603, 603, 603, 603, 603, 603, 603, 604, 653, 681, 703, 725, 756, 800, 866, 893, 908, 919, 931, 947, 972, 1009, 1025, 1033, 1039, 1045, 1055, 1070, 1094, 1103, 1108, 1111, 1115, 1121, 1130, 1145, 1151, 1153, 1154, 1156, 1160, 1166, 1176, 1180, 1181, 1181, 1182, 1184, 1188, 1194, 1196, 1196, 1196, 1196, 1197, 1199, 1203, 1204, 1204, 1204, 1204, 1204, 1205, 1207, 1207, 1207, 1207, 1207, 1207, 1207, 1208,
]

def firstRowBlockStart (bi : ℕ) : ℕ := firstRowBlockStarts.getD bi 1208
def firstRowBlockStop (bi : ℕ) : ℕ := firstRowBlockStarts.getD (bi + 1) 1208

def firstRowBlockSlice (bi : ℕ) : List (ℕ × FirstRowKey) :=
  (firstRowAt.drop (firstRowBlockStart bi)).take (firstRowBlockStop bi - firstRowBlockStart bi)

def firstRowBlockCheck (bi : ℕ) : Bool :=
  decide (firstRowBlockSlice bi = firstGenRowsBlock bi)

/-- B-table batches: at most 28 entries each (220 entries in 8 batches). -/
def firstBBatch (k : ℕ) : List (FirstRowKey × List (ℕ × ℤ)) :=
  (firstBTable.drop (28 * k)).take 28

def firstBEntryCheck (e : FirstRowKey × List (ℕ × ℤ)) : Bool :=
  decide (e.2 = firstBSparse e.1)

def firstBBatchCheck (k : ℕ) : Bool :=
  (firstBBatch k).all firstBEntryCheck

def firstBKeyBatch (k : ℕ) : List FirstRowKey :=
  (firstBBatch k).map Prod.fst

def firstBKeyBatchNodup (k : ℕ) : Bool :=
  decide (firstBKeyBatch k).Nodup


def firstBoundedRows (bi : ℕ) : List (ℕ × FirstRowKey) :=
  let p := firstBlockParam bi
  let i := p.1
  let r := p.2.1
  let m := p.2.2
  ([true, false] : List Bool).flatMap fun mid =>
    (List.range 6).flatMap fun x =>
      (List.range 4).flatMap fun y =>
        boundedBlockRows ((i = 1 ∨ i = 3) ∧ r < 9 ∧ m < 7 ∧ 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1)
          5 9 15 (fun f => 2 * f + (2 + r) * x + (4 + (if mid then 2 * m + 1 else 6 - m)) * y)
          (fun f c => (firstBlockIndex i r m,
            ⟨i, firstBranch mid, x, y, c, f⟩))

theorem firstBoundedRows_eq (bi : ℕ) : firstGenRowsBlock bi = firstBoundedRows bi := by
  simp only [firstGenRowsBlock, firstBoundedRows, boundedBlockRows_eq, firstIsRow, and_assoc, Nat.add_assoc]

theorem firstBoundedRows_check (bi : ℕ) {xs : List (ℕ × FirstRowKey)}
    (e : firstRowBlockSlice bi = xs)
    (h : decide (xs = firstBoundedRows bi) = true) : firstRowBlockCheck bi = true := by
  unfold firstRowBlockCheck
  rw [e, firstBoundedRows_eq]
  exact h

#print axioms firstBoundedRows_check

end Conjectures.Erdos.P931.FourThree
