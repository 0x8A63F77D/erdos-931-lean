module
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed integer encodings of finite rectangular arrays

A zero packed integer with digits of absolute value less than the radix
has all digits zero. The same fact holds for a rectangle with the outer
radix raised to the inner length. Negative digits are allowed.
-/

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix
noncomputable section

variable {α β γ : Type*}

/-- Signed radix expansion. The head is the least significant digit. -/
def pack (b : ℕ) (f : α → ℤ) : List α → ℤ
  | [] => 0
  | a :: as => f a + b * pack b f as

theorem pack_lt (b : ℕ) (f : α → ℤ) (as : List α)
    (h : ∀ a ∈ as, (f a).natAbs < b) :
    (pack b f as).natAbs < b ^ as.length := by
  induction as with
  | nil => simp [pack]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [pack, List.length_cons, pow_succ']
    refine lt_of_le_of_lt (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hmul := Nat.mul_le_mul_left b ht
    rw [Nat.mul_succ] at hmul
    omega

theorem extract (b : ℕ) (hb : 0 < b) (f : α → ℤ) (as : List α)
    (h : ∀ a ∈ as, (f a).natAbs < b) (hz : pack b f as = 0) :
    ∀ a ∈ as, f a = 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [pack] at hz
    have hdiv : (b:ℤ) ∣ f a := by
      refine ⟨-pack b f as, ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left hz
    have ha := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
      simpa only [Int.natAbs_natCast] using h a List.mem_cons_self)
    rw [ha,zero_add] at hz
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hb.ne'))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ht x hx

theorem pack_zero (b : ℕ) (as : List α) : pack b (fun _ => 0) as = 0 := by
  induction as <;> simp_all [pack]

theorem pack_add (b : ℕ) (as : List α) (f g : α → ℤ) :
    pack b (fun a => f a + g a) as = pack b f as + pack b g as := by
  induction as with
  | nil => simp [pack]
  | cons a as ih => rw [pack,pack,pack,ih]; ring

theorem pack_mul_left (b : ℕ) (as : List α) (z : ℤ) (f : α → ℤ) :
    pack b (fun a => z * f a) as = z * pack b f as := by
  induction as with
  | nil => simp [pack]
  | cons a as ih => rw [pack,pack,ih]; ring

theorem pack_mul_right (b : ℕ) (as : List α) (z : ℤ) (f : α → ℤ) :
    pack b (fun a => f a * z) as = pack b f as * z := by
  induction as with
  | nil => simp [pack]
  | cons a as ih => rw [pack,pack,ih]; ring

/-- One rectangular array represented as a sum of separable terms. -/
def cell (w : γ → ℤ) (X : γ → α → ℤ) (Y : γ → β → ℤ) (a : α) (b : β) :
    List γ → ℤ
  | [] => 0
  | c :: cs => w c * X c a * Y c b + cell w X Y a b cs

def tensor (B : ℕ) (as : List α) (bs : List β)
    (w : γ → ℤ) (X : γ → α → ℤ) (Y : γ → β → ℤ) : List γ → ℤ
  | [] => 0
  | c :: cs => w c * pack B (X c) as * pack (B ^ as.length) (Y c) bs +
      tensor B as bs w X Y cs

theorem tensor_eq (B : ℕ) (as : List α) (bs : List β)
    (w : γ → ℤ) (X : γ → α → ℤ) (Y : γ → β → ℤ) (cs : List γ) :
    tensor B as bs w X Y cs =
      pack (B ^ as.length) (fun b => pack B (fun a => cell w X Y a b cs) as) bs := by
  induction cs with
  | nil => simp only [tensor, cell, pack_zero]
  | cons c cs ih =>
    simp only [tensor, cell, ih, pack_add, pack_mul_right B as, pack_mul_left B as,
      pack_mul_left (B ^ as.length) bs]

theorem tensor_zero (B : ℕ) (hB : 0 < B) (as : List α) (bs : List β)
    (w : γ → ℤ) (X : γ → α → ℤ) (Y : γ → β → ℤ) (cs : List γ)
    (hb : ∀ a ∈ as, ∀ b ∈ bs, (cell w X Y a b cs).natAbs < B)
    (hz : tensor B as bs w X Y cs = 0) :
    ∀ a ∈ as, ∀ b ∈ bs, cell w X Y a b cs = 0 := by
  rw [tensor_eq] at hz
  have ho := extract _ (pow_pos hB _) _ _ (fun b h =>
    pack_lt _ _ _ (fun a ha => hb a ha b h)) hz
  intro a ha b h
  exact extract B hB _ as (fun i hi => hb i hi b h) (ho b h) a ha

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.tensor_zero
