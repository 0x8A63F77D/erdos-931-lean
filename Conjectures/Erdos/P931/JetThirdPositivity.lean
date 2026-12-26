module
public import Conjectures.Erdos.P931.JetThirdWitnessCore
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
An open slope interval needs strictly positive leading coefficient,
not one preassigned monomial.  Homogenization makes this an exact
integer positivity check. This reduces the constraints on the kernel
witness while proving exactly the same all-slope conclusion.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

/-- For a list of degree at most n, substitute
z=(a+b*w)/(c+d*w), then multiply by (c+d*w)^n. -/
def homogenize (a b c d : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, x::_ => [x]
  | n+1, x::xs =>
    addCoeffs (scaleCoeffs x (powLinear c d (n+1) [1]))
      (mulLinear a b (homogenize a b c d n xs))

theorem evalCoeffs_homogenize (a b c d : ℤ) (n : ℕ) (cs : List ℤ) (w : ℚ)
    (hlen : cs.length ≤ n+1) (hden : (c : ℚ)+(d : ℚ)*w ≠ 0) :
    evalCoeffs (homogenize a b c d n cs) w =
      ((c : ℚ)+(d : ℚ)*w)^n *
        evalCoeffs cs (((a : ℚ)+(b : ℚ)*w)/((c : ℚ)+(d : ℚ)*w)) := by
  induction n generalizing cs with
  | zero =>
    cases cs with
    | nil => simp [homogenize, evalCoeffs]
    | cons x xs =>
      have hx : xs = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst xs
      simp [homogenize, evalCoeffs]
  | succ n ih =>
    cases cs with
    | nil => simp [homogenize, evalCoeffs]
    | cons x xs =>
      have ht : xs.length ≤ n+1 := by
        simp only [List.length_cons] at hlen
        omega
      rw [homogenize, evalCoeffs_add, evalCoeffs_scale, evalCoeffs_mulLinear,
        evalCoeffs_powLinear, ih xs ht, evalCoeffs_cons]
      norm_num [evalCoeffs]
      rw [pow_succ]
      field_simp [hden]

theorem evalCoeffs_nonneg (cs : List ℤ) (w : ℚ) (hw : 0 ≤ w)
    (hc : ∀ x ∈ cs, 0 ≤ x) : 0 ≤ evalCoeffs cs w := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons x xs ih =>
    rw [evalCoeffs_cons]
    exact add_nonneg (by exact_mod_cast hc x (by simp))
      (mul_nonneg hw (ih (fun u hu => hc u (by simp [hu]))))

theorem evalCoeffs_pos (cs : List ℤ) (w : ℚ) (hw : 0 < w)
    (hc : ∀ x ∈ cs, 0 ≤ x) (hs : 0 < cs.sum) :
    0 < evalCoeffs cs w := by
  induction cs with
  | nil => simp at hs
  | cons x xs ih =>
    have hx := hc x (by simp)
    have ht (u : ℤ) (hu : u ∈ xs) := hc u (by simp [hu])
    rw [evalCoeffs_cons]
    by_cases hp : 0 < x
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp)
        (mul_nonneg (le_of_lt hw) (evalCoeffs_nonneg xs w (le_of_lt hw) ht))
    · have hz : x = 0 := le_antisymm (le_of_not_gt hp) hx
      have htail : 0 < xs.sum := by
        rw [List.sum_cons, hz, zero_add] at hs
        exact hs
      rw [hz, Int.cast_zero, zero_add]
      exact mul_pos hw (ih ht htail)

def posCoeffsTest (cs : List ℤ) : Bool :=
  cs.all (fun x => decide (0 ≤ x)) && decide (0 < cs.sum)

theorem posCoeffsTest_sound (cs : List ℤ) (h : posCoeffsTest cs = true)
    (w : ℚ) (hw : 0 < w) : 0 < evalCoeffs cs w := by
  unfold posCoeffsTest at h
  have hh := Bool.and_eq_true_iff.mp h
  exact evalCoeffs_pos cs w hw
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp hh.1 x hx))
    (of_decide_eq_true hh.2)

/-- No numerical sampling of the interval. Every positive rational
w supplies a strictly positive evaluation. -/
theorem homogenize_pos_sound (a b c d : ℤ) (n : ℕ) (cs : List ℤ)
    (hlen : cs.length ≤ n+1)
    (h : posCoeffsTest (homogenize a b c d n cs) = true)
    (w : ℚ) (hw : 0 < w) (hd : 0 < (c : ℚ)+(d : ℚ)*w) :
    0 < evalCoeffs cs (((a : ℚ)+(b : ℚ)*w)/((c : ℚ)+(d : ℚ)*w)) := by
  have hp := posCoeffsTest_sound _ h w hw
  rw [evalCoeffs_homogenize a b c d n cs w hlen (ne_of_gt hd)] at hp
  by_contra hn
  have hnon := mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (le_of_lt hd) n) (le_of_not_gt hn)
  exact (not_lt_of_ge hnon) hp

/-- First open interval of the triple proof.  The polynomial q is
the actual contracted leading group of one fixed witness. -/
theorem firstOpen_headPositive (gs : List ZJetGroup)
    (hlen : (headCoeffs gs 26 (-10)).length ≤ 20)
    (hpos : posCoeffsTest (homogenize 6 7 6 6 19 (headCoeffs gs 26 (-10))) = true)
    (z : ℚ) (ha : 1 < z) (hb : z < 7/6) :
    0 < (gs.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum := by
  let w : ℚ := (6*z-6)/(7-6*z)
  have hn : 0 < 7-6*z := by linarith
  have hw : 0 < w := div_pos (by linarith) hn
  have hd : (0 : ℚ) < 6+6*w := by positivity
  have hz : (6+7*w)/(6+6*w) = z := by
    apply (div_eq_iff (ne_of_gt hd)).2
    unfold w
    field_simp [ne_of_gt hn]
    ring
  have hp := homogenize_pos_sound 6 7 6 6 19 (headCoeffs gs 26 (-10)) hlen hpos
    w hw (by exact_mod_cast hd)
  change 0 < evalCoeffs (headCoeffs gs 26 (-10)) ((6+7*w)/(6+6*w)) at hp
  rw [hz, headCoeffs_sound] at hp
  exact hp

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.evalCoeffs_homogenize
#print axioms Conjectures.Erdos.P931.JetThirdCore.homogenize_pos_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpen_headPositive
