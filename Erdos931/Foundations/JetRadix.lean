module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Abs

/-!
Strict signed-radix extraction.  This checks an exact equality in Z,
not a hash or a modular consistency condition.  The hypothesis binds
the actual row sums, not the individual input entries alone.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.Radix

def pack (B : ℤ) : (n : ℕ) → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + B * pack B n (fun i => f (i+1))

theorem pack_add (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    pack B n (fun i => f i + g i) = pack B n f + pack B n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih]
    ring

theorem pack_smul (B w : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    pack B n (fun i => w * f i) = w * pack B n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih]
    ring

/-- Strict signed digit bounds make extraction injective at zero. -/
theorem digits_zero (B : ℤ) (hB : 0 < B) (n : ℕ) (f : ℕ → ℤ)
    (hb : ∀ i < n, 2 * |f i| < B) (hz : pack B n f = 0) :
    ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    rw [pack] at hz
    have hd := hb 0 (Nat.succ_pos n)
    have hh : |f 0| < B := by linarith [abs_nonneg (f 0)]
    obtain ⟨hl, hu⟩ := abs_lt.mp hh
    have ht : pack B n (fun i => f (i+1)) = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hh : pack B n (fun i => f (i+1)) ≤ -1 := by omega
        have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hB)
        linarith
      · have hh : 1 ≤ pack B n (fun i => f (i+1)) := by omega
        have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hB)
        linarith
    have hf : f 0 = 0 := by simpa [ht] using hz
    intro i hi
    cases i with
    | zero => exact hf
    | succ i =>
      exact ih (fun j => f (j+1))
        (fun j hj => hb (j+1) (by omega)) ht i (by omega)

structure Term where
  weight : ℤ
  values : List ℤ
  deriving Repr

def Term.at (t : Term) (i : ℕ) : ℤ := t.values[i]?.getD 0

def dot (ts : List Term) (j : ℕ) : ℤ :=
  (ts.map (fun t => t.weight * t.at j)).sum

def packDot (B : ℤ) (n : ℕ) (ts : List Term) : ℤ :=
  (ts.map (fun t => t.weight * pack B n t.at)).sum

theorem pack_zero (B : ℤ) (n : ℕ) :
    pack B n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

theorem packDot_eq (B : ℤ) (n : ℕ) (ts : List Term) :
    packDot B n ts = pack B n (dot ts) := by
  induction ts with
  | nil =>
    unfold packDot dot
    simp only [List.map_nil, List.sum_nil]
    exact (pack_zero B n).symm
  | cons t ts ih =>
    change t.weight * pack B n t.at + packDot B n ts =
      pack B n (fun i => t.weight * t.at i + dot ts i)
    rw [pack_add, pack_smul, ih]

/-- A precisely stated coordinate bound.  It is enough to evaluate
small integer entry/weight bounds independently of any cancellation. -/
theorem dot_bound (ts : List Term) (j : ℕ) (W C : ℤ)
    (hW : 0 ≤ W)
    (hall : ∀ t ∈ ts, |t.weight| ≤ W ∧ |t.at j| ≤ C) :
    |dot ts j| ≤ (ts.length : ℤ) * W * C := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    have htc := hall t (by simp)
    have htail := ih (fun u hu => hall u (by simp [hu]))
    have hprod : |t.weight * t.at j| ≤ W * C := by
      rw [abs_mul]
      exact mul_le_mul htc.1 htc.2 (abs_nonneg _) hW
    change |t.weight * t.at j + dot ts j| ≤
      ((ts.length + 1 : ℕ) : ℤ) * W * C
    push_cast
    calc
      _ ≤ |t.weight * t.at j| + |dot ts j| := abs_add_le _ _
      _ ≤ W*C + (ts.length : ℤ)*W*C := add_le_add hprod htail
      _ = _ := by ring

theorem exact_rows_zero (B W C : ℤ) (n : ℕ) (ts : List Term)
    (hB : 0 < B) (hW : 0 ≤ W)
    (hsize : 2 * (ts.length : ℤ) * W * C < B)
    (hentry : ∀ j < n, ∀ t ∈ ts, |t.weight| ≤ W ∧ |t.at j| ≤ C)
    (hzero : packDot B n ts = 0) :
    ∀ j < n, dot ts j = 0 := by
  apply digits_zero B hB n (dot ts)
  · intro j hj
    have hd := dot_bound ts j W C hW (hentry j hj)
    linarith
  · rwa [packDot_eq] at hzero

end Conjectures.Erdos.P931.Radix

#print axioms Conjectures.Erdos.P931.Radix.digits_zero
#print axioms Conjectures.Erdos.P931.Radix.packDot_eq
#print axioms Conjectures.Erdos.P931.Radix.exact_rows_zero
