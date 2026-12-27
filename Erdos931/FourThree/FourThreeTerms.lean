module
public import Erdos931.Foundations.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] {n : ℕ}

structure Col (n : ℕ) where
  u : ℕ
  v : ℕ
  s : ℕ
  t : ℕ
  bound : s+3*t ≤ n

def mono (c : Col n) (X Y Z W : LS K) := X^c.u * Y^c.v * Z^c.s * W^c.t

theorem clearSecond (c : Col n) (X Y o p : LS K) (ho : o ≠ 0) :
    o^n * mono c X Y (R o p) (S o p) =
      o^(n-(c.s+3*c.t)) * (X^c.u * Y^c.v) * p^c.s * V o p^c.t := by
  have r : o * R o p = p := mul_div_cancel₀ _ ho
  unfold mono
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel c.bound,pow_add,pow_add,pow_mul]
  rw [← (brackets ho p).1]
  conv_rhs =>
    lhs
    rhs
    rw [← r]
  ring

variable {X Y o p : LS K}
theorem finiteTerm (hn : 0 < n) (c : Col n) (hx : jetOrder 0 X) (hy : jetOrder 0 Y)
    {d : ℤ} (a : jetOrder d o) (b : jetOrder d p) (v : jetOrder (3*d) (V o p)) :
    jetOrder (n*d) (o^n * mono c X Y (R o p) (S o p)) := by
  by_cases h : o = 0
  · rw [h,zero_pow hn.ne',zero_mul]
    exact jetOrder_zero _
  rw [clearSecond c X Y o p h]
  refine lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power a _)
    (jetOrder_mul (power hx _) (power hy _))) (power b _)) (power v _)) ?_
  rw [Nat.cast_sub c.bound]
  push_cast
  exact le_of_eq (by ring)

theorem finiteOrders (hn : 0 < n) (c : Col n) (hx : jetOrder 0 X) (hy : jetOrder 0 Y) :
    let T := o^n * mono c X Y (R o p) (S o p)
    (jetOrder 0 o → jetOrder 0 p → jetOrder 0 T) ∧
    (Mark o p → jetOrder (-(n:ℤ)) T) := by
  constructor
  · intro a b
    have v : jetOrder 0 (V o p) :=
      jetOrder_sub (jetOrder_mul a (regularD b)) (jetOrder_mul b (regularD a))
    simpa using finiteTerm hn c hx hy a b v
  intro h
  obtain ⟨a,b,v,_⟩ := markBounds h
  simpa using finiteTerm hn c hx hy a b (lower v (by decide))

#print axioms clearSecond
#print axioms finiteTerm
#print axioms finiteOrders


/-- Read successive sparse coordinates from the most recent list suffix.
An out-of-order term restarts from the original list. -/
def sparseWalk (cs : List ℤ) : List (ℕ × ℤ) → ℕ → List ℤ → ℤ
  | [], _, _ => 0
  | (j, v) :: ts, i, suffix =>
    let ys := if i ≤ j then suffix.drop (j-i) else cs.drop j
    Int.add (Int.mul (ys.headD 0) v) (sparseWalk cs ts j ys)

theorem sparseWalk_spec (cs : List ℤ) (ts : List (ℕ × ℤ)) (i : ℕ) (a : ℤ) :
    ts.foldl (fun acc p => acc + cs.getD p.1 0 * p.2) a =
      a + sparseWalk cs ts i (cs.drop i) := by
  induction ts generalizing i a with
  | nil => simp [sparseWalk]
  | cons p ts ih =>
    rcases p with ⟨j,v⟩
    have d : (if i ≤ j then (cs.drop i).drop (j-i) else cs.drop j) = cs.drop j := by
      split
      · rename_i h
        rw [List.drop_drop, Nat.add_sub_of_le h]
      · rfl
    have e : (cs.drop j).headD 0 = cs.getD j 0 := by
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    rw [List.foldl_cons, ih j, sparseWalk]
    simp only [d, e]
    exact Int.add_assoc _ _ _

def sparseRow (cs : List ℤ) (ts : List (ℕ × ℤ)) : Bool :=
  decide (sparseWalk cs ts 0 cs = 0)

theorem sparseRow_zero {cs : List ℤ} {ts : List (ℕ × ℤ)} (h : sparseRow cs ts = true) :
    ts.foldl (fun acc p => acc + cs.getD p.1 0 * p.2) 0 = 0 := by
  have hv : sparseWalk cs ts 0 cs = 0 := of_decide_eq_true h
  rw [sparseWalk_spec _ _ 0, List.drop_zero, hv, Int.zero_add]

theorem sparseRow_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

#print axioms sparseRow_zero

/-- Multiply the natural factors before casting and multiplying a signed
coefficient. The equality below is valid for arbitrary input lists. -/
def blockFactor (n i r m u q : ℕ) : ℤ :=
  if Nat.ble r u && Nat.ble q m && Nat.ble q n then
    Int.ofNat (Nat.mul (Nat.mul (Nat.choose u r) (Nat.pow i (u-r)))
      (Nat.mul (Nat.pow 4 q) (Nat.choose (n-q) (m-q))))
  else 0

def blockContract {k : ℕ} (n i r m : ℕ) : List (Col k × ℤ) → ℤ
  | [] => 0
  | (a,v) :: es => Int.add (Int.mul v (blockFactor n i r m a.u (a.v / 2)))
    (blockContract n i r m es)

theorem blockContract_spec {k : ℕ} (n i r m : ℕ) (es : List (Col k × ℤ)) (a : ℤ) :
    es.foldl (fun acc e =>
      let x := e.1
      let q := x.v / 2
      acc + if r ≤ x.u ∧ q ≤ m ∧ q ≤ n then
        e.2 * (Nat.choose x.u r : ℤ) * (i : ℤ)^(x.u-r) * 4^q *
          (Nat.choose (n-q) (m-q) : ℤ)
      else 0) a = a + blockContract n i r m es := by
  induction es generalizing a with
  | nil => simp [blockContract]
  | cons e es ih =>
    rcases e with ⟨x,v⟩
    rw [List.foldl_cons, ih, blockContract]
    have mul : (if r ≤ x.u ∧ x.v/2 ≤ m ∧ x.v/2 ≤ n then
        v * (Nat.choose x.u r : ℤ) * (i : ℤ)^(x.u-r) * 4^(x.v/2) *
          (Nat.choose (n-x.v/2) (m-x.v/2) : ℤ)
      else 0) = Int.mul v (blockFactor n i r m x.u (x.v/2)) := by
      unfold blockFactor
      simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]
      split
      · change _ = v * (((Nat.choose x.u r * i ^ (x.u-r)) *
          (4 ^ (x.v/2) * Nat.choose (n-x.v/2) (m-x.v/2)) : ℕ) : ℤ)
        simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]
      · exact (Int.mul_zero v).symm
    dsimp only
    rw [mul]
    exact Int.add_assoc _ _ _

#print axioms blockContract_spec



/-- The last index of each enumerated row runs through a strict initial
segment, in the original order. -/
theorem blockInitial {α : Type} (m n : ℕ) (value : ℕ → α) :
    (List.range (min m n)).map value =
      (List.range m).flatMap (fun i => if i < n then [value i] else []) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ← ih]
    by_cases h : m < n
    · rw [min_eq_left (show m+1 ≤ n by omega), min_eq_left (show m ≤ n by omega),
          List.range_succ, List.map_append]
      simp [h]
    · rw [min_eq_right (show n ≤ m+1 by omega), min_eq_right (show n ≤ m by omega)]
      simp [h]

def boundedBlockRows {α : Type} (valid : Prop) [Decidable valid] (fCap cCap limit : ℕ)
    (cost : ℕ → ℕ) (entry : ℕ → ℕ → α) : List α :=
  if valid then
    (List.range fCap).flatMap fun f =>
      (List.range (min cCap (limit - cost f))).map (entry f)
  else []

theorem boundedBlockRows_eq {α : Type} (valid : Prop) [Decidable valid] (fCap cCap limit : ℕ)
    (cost : ℕ → ℕ) (entry : ℕ → ℕ → α) :
    boundedBlockRows valid fCap cCap limit cost entry =
      ((List.range fCap).flatMap fun f =>
        (List.range cCap).flatMap fun c =>
          if valid ∧ c + cost f < limit then [entry f c] else []) := by
  unfold boundedBlockRows
  by_cases h : valid
  · have e : ∀ c f : ℕ, c < limit - cost f ↔ c + cost f < limit := by
      intros
      omega
    simp only [h, ite_true, true_and, blockInitial, e]
  · simp [h]

#print axioms boundedBlockRows_eq

end Conjectures.Erdos.P931.FourThree
