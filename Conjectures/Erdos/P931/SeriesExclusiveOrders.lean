module
public import Conjectures.Erdos.P931.SeriesLocalDerivative

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.Exclusive
variable {K : Type*} [Field K]
local notation "D" => LaurentSeries.derivative K

def V (f g : LS K) := f * D g - g * D f
def R (f g : LS K) := g / f
def S (f g : LS K) := (1 / f) * D (R f g)
def T (f g : LS K) := (1 / f) * D (S f g)
def U (f g : LS K) := R f g * T f g - 3 * S f g ^ 2
def B (x v : LS K) := x * D v - 3 * D x * v

variable {f g x y : LS K}

theorem brackets (hf : f ≠ 0) (g : LS K) :
    f ^ 3 * S f g = V f g ∧ f ^ 5 * T f g = B f (V f g) ∧
    f ^ 5 * U f g = B g (V f g) := by
  have hs : S f g = V f g / f ^ 3 := by
    unfold S R V
    rw [laurent_derivative_div _ _ hf]
    field_simp
  have hd : D (f ^ 3) = 3 * D f * f ^ 2 := by
    rw [pow_succ, pow_two, laurent_derivative_mul, laurent_derivative_mul]
    ring
  have ht : T f g = B f (V f g) / f ^ 5 := by
    unfold T B
    rw [hs, laurent_derivative_div _ _ (pow_ne_zero 3 hf), hd]
    field_simp
  refine ⟨by rw [hs, mul_div_cancel₀ _ (pow_ne_zero 3 hf)],
    by rw [ht, mul_div_cancel₀ _ (pow_ne_zero 5 hf)], ?_⟩
  unfold U R
  rw [hs, ht]
  unfold B V
  field_simp
  ring

theorem lower {a b : ℤ} (h : jetOrder a x) (e : b ≤ a) : jetOrder b x :=
  fun j hj => h j (lt_of_lt_of_le hj e)

theorem regularD (h : jetOrder 0 x) : jetOrder 0 (D x) := by
  intro j hj
  rw [coeff_derivative_laurent]
  by_cases e : j + 1 = 0
  · simp [e]
  rw [h _ (by omega), mul_zero]

theorem add {n : ℤ} (h : jetOrder n x) (i : jetOrder n y) : jetOrder n (x + y) := by
  intro j hj
  rw [HahnSeries.coeff_add, h j hj, i j hj, zero_add]

theorem one : jetOrder 0 (1 : LS K) := by
  simpa [seriesConstant, HahnSeries.single_zero_one] using seriesConstant_order (1 : K)

theorem power {n : ℤ} (h : jetOrder n x) (k : ℕ) : jetOrder (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using (one (K := K))
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact jetOrder_mul ih h

theorem bracketBound {a b c d n : ℤ} (hx : jetOrder a x) (hd : jetOrder b (D x))
    (hy : jetOrder c y) (he : jetOrder d (D y)) (p : n ≤ a+d) (q : n ≤ b+c) :
    jetOrder n (B x y) := by
  have h := lower (jetOrder_mul hd hy) q
  unfold B
  rw [mul_assoc (3 : LS K), show (3 : LS K) * (D x * y) =
    D x * y + D x * y + D x * y by ring]
  exact jetOrder_sub (lower (jetOrder_mul hx he) p) (add (add h h) h)

def Mark (f g : LS K) :=
  (jetOrder 0 f ∧ jetOrder (-1) g) ∨ (jetOrder (-1) f ∧ jetOrder 0 g)

theorem markBounds (h : Mark f g) :
    jetOrder (-1) f ∧ jetOrder (-1) g ∧ jetOrder (-2) (V f g) ∧
    jetOrder (-3) (D (V f g)) ∧ jetOrder (-4) (B f (V f g)) ∧
    jetOrder (-4) (B g (V f g)) ∧ jetOrder (-2) ((g-f)^2) := by
  obtain ⟨a,b,v⟩ : jetOrder (-1) f ∧ jetOrder (-1) g ∧ jetOrder (-2) (V f g) := by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨lower a (by decide), b, jetOrder_sub (jetOrder_mul a (jetOrder_derivative b))
        (jetOrder_mul b (jetOrder_derivative a))⟩
    · exact ⟨a, lower b (by decide), jetOrder_sub (jetOrder_mul a (jetOrder_derivative b))
        (jetOrder_mul b (jetOrder_derivative a))⟩
  have w := jetOrder_derivative v
  exact ⟨a,b,v,w,bracketBound a (jetOrder_derivative a) v w (by decide) (by decide),
    bracketBound b (jetOrder_derivative b) v w (by decide) (by decide),
    power (jetOrder_sub b a) 2⟩

structure Column where
  a : ℕ
  b : ℕ
  k : ℕ
  l : ℕ
  m : ℕ
  u : ℕ
  bound : k + 3*l + 5*m + 5*u ≤ 19

def term (x y f g : LS K) (c : Column) :=
  x^(2*c.a) * y^(2*c.b) * R f g^c.k * S f g^c.l * T f g^c.m * U f g^c.u

theorem clear (hf : f ≠ 0) (x y g : LS K) (c : Column) :
    f^19 * term x y f g c =
    f^(19-(c.k+3*c.l+5*c.m+5*c.u)) * (x^(2*c.a) * y^(2*c.b)) *
      g^c.k * V f g^c.l * B f (V f g)^c.m * B g (V f g)^c.u := by
  obtain ⟨hs,ht,hu⟩ := brackets hf g
  have hr : f * R f g = g := mul_div_cancel₀ g hf
  unfold term
  conv_lhs =>
    arg 1
    rw [← Nat.sub_add_cancel c.bound, pow_add, pow_add, pow_add, pow_add,
      pow_mul, pow_mul, pow_mul]
  rw [← hu, ← ht, ← hs]
  conv_rhs =>
    lhs
    lhs
    lhs
    rhs
    rw [← hr]
  ring

theorem termOrder {d : ℤ} (hx : jetOrder 0 x) (hy : jetOrder 0 y)
    (a : jetOrder d f) (b : jetOrder d g) (v : jetOrder (3*d) (V f g))
    (t : jetOrder (5*d) (B f (V f g))) (u : jetOrder (5*d) (B g (V f g)))
    (c : Column) : jetOrder (19*d) (f^19 * term x y f g c) := by
  by_cases hf : f = 0
  · rw [hf, zero_pow (by decide : 19 ≠ 0), zero_mul]
    exact jetOrder_zero _
  rw [clear hf]
  refine lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (jetOrder_mul
    (jetOrder_mul (power a _) (jetOrder_mul (power hx _) (power hy _)))
    (power b _)) (power v _)) (power t _)) (power u _)) ?_
  rw [Nat.cast_sub c.bound]
  push_cast
  exact le_of_eq (by ring)

variable {ι : Type*}
def eval (s : Finset ι) (w : ι → LS K) (c : ι → Column) (x y f g : LS K) :=
  ∑ i ∈ s, w i * term x y f g (c i)

theorem sumOrder {n : ℤ} (s : Finset ι) (p : ι → LS K)
    (h : ∀ i ∈ s, jetOrder n (p i)) : jetOrder n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact jetOrder_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (s : Finset ι) (w : ι → LS K) (c : ι → Column)
    (hw : ∀ i ∈ s, jetOrder 0 (w i)) (hx : jetOrder 0 x) (hy : jetOrder 0 y)
include hw hx hy

theorem polynomial {d : ℤ} (a : jetOrder d f) (b : jetOrder d g)
    (v : jetOrder (3*d) (V f g)) (t : jetOrder (5*d) (B f (V f g)))
    (u : jetOrder (5*d) (B g (V f g))) :
    jetOrder (19*d) (f^19 * eval s w c x y f g) := by
  unfold eval
  rw [Finset.mul_sum]
  apply sumOrder
  intro i hi
  rw [mul_left_comm]
  simpa only [zero_add] using jetOrder_mul (hw i hi) (termOrder hx hy a b v t u (c i))

theorem ordinary (a : jetOrder 0 f) (b : jetOrder 0 g) :
    jetOrder 0 (f^19 * eval s w c x y f g) := by
  have v : jetOrder 0 (V f g) :=
    jetOrder_sub (jetOrder_mul a (regularD b)) (jetOrder_mul b (regularD a))
  exact polynomial s w c hw hx hy a b v
    (bracketBound a (regularD a) v (regularD v) (by decide) (by decide))
    (bracketBound b (regularD b) v (regularD v) (by decide) (by decide))

def roots (x y : LS K) := x^6 * (x^2-1)^5 * y^4 * (y^2-1)^3
def Root (x y : LS K) := jetOrder 1 x ∨ jetOrder 1 (x^2-1) ∨
  jetOrder 1 y ∨ jetOrder 1 (y^2-1)

omit hw in
theorem rootOrder (r : Root x y) : jetOrder 3 (roots x y) := by
  have a : jetOrder 0 (x^2-1) := jetOrder_sub (power hx 2) one
  have b : jetOrder 0 (y^2-1) := jetOrder_sub (power hy 2) one
  rcases r with h | h | h | h
  · exact lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power h 6) (power a 5))
      (power hy 4)) (power b 3)) (by decide)
  · exact lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power hx 6) (power h 5))
      (power hy 4)) (power b 3)) (by decide)
  · exact lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power hx 6) (power a 5))
      (power h 4)) (power b 3)) (by decide)
  · exact lower (jetOrder_mul (jetOrder_mul (jetOrder_mul (power hx 6) (power a 5))
      (power hy 4)) (power h 3)) (by decide)

def psi (x y f g p : LS K) := f^19 * (g-f)^2 * roots x y * p

theorem exclusive (h : Mark f g) (r : Root x y) :
    jetOrder (-19) (f^19 * eval s w c x y f g) ∧
    jetOrder (-18) (psi x y f g (eval s w c x y f g)) := by
  obtain ⟨a,b,v,_,t,u,q⟩ := markBounds h
  have p := polynomial s w c hw hx hy a b (lower v (by decide))
    (lower t (by decide)) (lower u (by decide))
  refine ⟨p, ?_⟩
  unfold psi
  rw [mul_right_comm _ (roots x y), mul_right_comm (f^19)]
  exact jetOrder_mul (jetOrder_mul p q) (rootOrder hx hy r)

theorem ordinaryPsi (a : jetOrder 0 f) (b : jetOrder 0 g) :
    jetOrder 0 (psi x y f g (eval s w c x y f g)) := by
  have e : jetOrder 0 (x^2-1) := jetOrder_sub (power hx 2) one
  have j : jetOrder 0 (y^2-1) := jetOrder_sub (power hy 2) one
  unfold psi
  rw [mul_right_comm _ (roots x y), mul_right_comm (f^19)]
  exact jetOrder_mul (jetOrder_mul (ordinary s w c hw hx hy a b)
    (power (jetOrder_sub b a) 2)) (jetOrder_mul (jetOrder_mul
      (jetOrder_mul (power hx 6) (power e 5)) (power hy 4)) (power j 3))

omit hw hx hy in
theorem localJets (a : K) (p q : RatFunc K) :
    let L := localRatAlg a
    let r := q / p
    let z := 1 / p * rationalDerivative r
    let t := 1 / p * rationalDerivative z
    L r = R (L p) (L q) ∧ L z = S (L p) (L q) ∧
    L t = T (L p) (L q) ∧ L (r*t-3*z^2) = U (L p) (L q) := by
  simp only [map_div₀, map_mul, map_one, map_sub, map_pow, map_ofNat,
    localRatDerivative_commutes, U, T, S, R, and_self]

#print axioms localJets
#print axioms ordinaryPsi
#print axioms clear
#print axioms termOrder
#print axioms polynomial
#print axioms rootOrder
#print axioms ordinary
#print axioms exclusive
#print axioms brackets
#print axioms markBounds
end Conjectures.Erdos.P931.Exclusive
