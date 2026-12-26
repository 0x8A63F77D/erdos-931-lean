module
public import Conjectures.Erdos.P931.SlopeMargins
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Five-plus-three slope coverage, monomial weights, and divisor margins

Stage A of the `5+3` first-order differential formalization for Proposition 5.1.
Reuses `SlopeMargins.fiveThreeCases`, `InSlopeCell`, `AffineCertificate`,
`affineCertificate_sound`, `leadingDominance`, and `fiveThreeMargin`.

Contents:
1. Structural validity of all 12 actual parameter rows (including `k = 5, l = 3`,
   positivity of `n, A, B`, interval ordering, certified pole margin, and the
   distinguished monomial `(u₀, v₀, s₀)` with `s₀ = max 0 ⌈-C₀/2⌉`).
2. Exact partition and coverage of `(4/3, 5/2) \ {2}` over `ℚ` by the 12 cells.
   The integer slope seam `z = 2` is explicitly left to the separate
   integer-ratio exclusion argument.
3. Monomial weights `(e, h) = (u + (k-1)s, v - (l-1)s)`, parity and `Y`-degree
   bounds matching `evidence/grid_interpolation.py`, exact equivalence between
   `AffineCertificate` and the Python integer loop bounds for `(5, 3)`, and
   both strict inequalities of `eq:firstweights` throughout every cell.
4. Per-pole and summed divisor margin identities matching `eq:firstdivisor`.

No finite interpolation matrix existence, local Laurent estimate, or integer
ratio exclusion is asserted here.
-/

namespace Conjectures.Erdos.P931
open scoped BigOperators

section TopMonomial

/-- Ceiling formula for `s₀ = max 0 ⌈-C/2⌉` in integer Euclidean division. -/
def topS (C : ℤ) : ℤ := max 0 ((-C + 1) / 2)

/-- Exact characterization of `topS C = max 0 ⌈-C/2⌉`. -/
theorem topS_spec (C : ℤ) :
    0 ≤ topS C ∧ 0 ≤ C + 2 * topS C ∧
      (0 < topS C → C + 2 * (topS C - 1) < 0) := by
  unfold topS
  by_cases h : 0 < (-C + 1) / 2
  · have hm : max 0 ((-C + 1) / 2) = (-C + 1) / 2 := max_eq_right h.le
    rw [hm]
    refine ⟨h.le, by omega, fun _ => by omega⟩
  · have hm : max 0 ((-C + 1) / 2) = 0 := max_eq_left (le_of_not_gt h)
    rw [hm]
    refine ⟨le_refl 0, by omega, fun hp => absurd hp (lt_irrefl 0)⟩

/-- Monomial exponents `(u, v, s)` for `X^u Y^v Z^s`. -/
structure Mono3 where
  u : ℕ
  v : ℕ
  s : ℕ
  deriving DecidableEq, Repr

/-- First pole weight `e = u + (k - 1) * s`. -/
def Mono3.weightE (k : ℕ) (m : Mono3) : ℤ :=
  (m.u : ℤ) + ((k : ℤ) - 1) * (m.s : ℤ)

/-- Second pole weight `h = v - (l - 1) * s`. -/
def Mono3.weightH (l : ℕ) (m : Mono3) : ℤ :=
  (m.v : ℤ) - ((l : ℤ) - 1) * (m.s : ℤ)

/-- Integer coordinates of the distinguished top monomial for `(k, l) = (5, 3)`. -/
def topSInt (c : SlopeCase) : ℤ := topS c.C
def topUInt (c : SlopeCase) : ℤ := c.E - 4 * topS c.C
def topVInt (c : SlopeCase) : ℤ := c.C + 2 * topS c.C

/-- Distinguished top monomial as natural exponents. Meaningful under `c.valid53`. -/
def topMono53 (c : SlopeCase) : Mono3 :=
  ⟨(topUInt c).toNat, (topVInt c).toNat, (topSInt c).toNat⟩

/-- Full parameter validity for a `(5, 3)` first-order interpolation row. -/
def SlopeCase.valid53 (c : SlopeCase) : Prop :=
  c.k = 5 ∧ c.l = 3 ∧
  0 < c.left ∧ c.left ≤ c.right ∧
  0 < c.n ∧ 0 < c.A ∧ 0 < c.B ∧
  c.certified ∧
  0 ≤ c.E ∧
  0 ≤ topUInt c ∧ 0 ≤ topVInt c ∧
  topSInt c ≤ (c.n : ℤ) ∧
  topVInt c / 2 ≤ (c.V : ℤ)

instance (c : SlopeCase) : Decidable c.valid53 :=
  inferInstanceAs (Decidable (
    c.k = 5 ∧ c.l = 3 ∧
    0 < c.left ∧ c.left ≤ c.right ∧
    0 < c.n ∧ 0 < c.A ∧ 0 < c.B ∧
    c.certified ∧
    0 ≤ c.E ∧
    0 ≤ topUInt c ∧ 0 ≤ topVInt c ∧
    topSInt c ≤ (c.n : ℤ) ∧
    topVInt c / 2 ≤ (c.V : ℤ)))

theorem fiveThreeCases_length : fiveThreeCases.length = 12 := by decide +kernel

theorem fiveThreeCases_all_valid :
    fiveThreeCases.all (fun c => decide c.valid53) = true := by decide +kernel

theorem fiveThree_valid {c : SlopeCase} (hc : c ∈ fiveThreeCases) : c.valid53 :=
  of_decide_eq_true (List.all_eq_true.mp fiveThreeCases_all_valid c hc)

/-- Exact distinguished top monomials matching `evidence/check-five-three-differential.py`. -/
def fiveThreeTopMonos : List Mono3 := [
  ⟨14, 1, 7⟩,
  ⟨27, 0, 6⟩,
  ⟨31, 1, 9⟩,
  ⟨32, 1, 6⟩,
  ⟨28, 0, 9⟩,
  ⟨33, 1, 6⟩,
  ⟨33, 1, 6⟩,
  ⟨28, 1, 9⟩,
  ⟨36, 0, 4⟩,
  ⟨29, 1, 4⟩,
  ⟨15, 1, 2⟩,
  ⟨16, 1, 4⟩
]

theorem fiveThreeCases_map_topMono :
    fiveThreeCases.map topMono53 = fiveThreeTopMonos := by decide +kernel

/-- The distinguished monomial realizes `(E, C₀)` exactly. -/
theorem topMono53_weights {c : SlopeCase} (hv : c.valid53) :
    (topMono53 c).weightE c.k = c.E ∧ (topMono53 c).weightH c.l = c.C := by
  obtain ⟨hk, hl, _, _, _, _, _, _, _, hu, hv0, _, _⟩ := hv
  have hs : 0 ≤ topSInt c := (topS_spec c.C).1
  unfold topMono53 Mono3.weightE Mono3.weightH
  rw [hk, hl]
  dsimp only
  rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv0, Int.toNat_of_nonneg hs]
  unfold topUInt topVInt topSInt
  omega

/-- The distinguished monomial satisfies the `Z`-degree and `Y`-degree bounds. -/
theorem topMono53_bounds {c : SlopeCase} (hv : c.valid53) :
    (topMono53 c).s ≤ c.n ∧ (topMono53 c).v / 2 ≤ c.V ∧
      (topMono53 c).v ≤ 2 * c.V + (c.C.emod 2).toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hv0, hsn, hvV⟩ := hv
  have hsn' : (topMono53 c).s ≤ c.n := by
    unfold topMono53
    dsimp only
    rw [Int.toNat_le]
    exact hsn
  have hvV' : (topMono53 c).v / 2 ≤ c.V := by
    unfold topMono53
    dsimp only
    omega
  have hv_mod : ((topMono53 c).v : ℤ) % 2 = c.C % 2 := by
    unfold topMono53
    dsimp only
    rw [Int.toNat_of_nonneg hv0]
    unfold topVInt
    omega
  have hv_le : (topMono53 c).v ≤ 2 * c.V + (c.C.emod 2).toNat := by
    have h1 : (topMono53 c).v = 2 * ((topMono53 c).v / 2) + (topMono53 c).v % 2 := by omega
    have h2 : (topMono53 c).v % 2 = (c.C.emod 2).toNat := by
      change (topMono53 c).v % 2 = (c.C % 2).toNat
      omega
    omega
  exact ⟨hsn', hvV', hv_le⟩

end TopMonomial

section SlopeCoverage

/-- Every rational slope in `(4/3, 5/2) \ {2}` belongs to one of the 12 cells.
The excluded integer slope `z = 2` is handled by the separate integer-ratio argument. -/
theorem fiveThree_cover {z : ℚ}
    (hl : (4 : ℚ) / 3 < z) (hr : z < 5 / 2) (h2 : z ≠ 2) :
    ∃ c ∈ fiveThreeCases, InSlopeCell c.left c.right z := by
  unfold fiveThreeCases InSlopeCell
  by_cases h1 : z < 3 / 2
  · exact ⟨⟨4/3, 3/2, 5, 3, 15, 3, 5, 42, -13, 7⟩, by simp, Or.inl ⟨hl, h1⟩⟩
  · by_cases h1e : z = 3 / 2
    · exact ⟨⟨3/2, 3/2, 5, 3, 19, 4, 5, 51, -12, 9⟩, by simp, Or.inr ⟨rfl, h1e⟩⟩
    · have h1g : (3 : ℚ) / 2 < z := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
      by_cases h3 : z < 5 / 3
      · exact ⟨⟨3/2, 5/3, 5, 3, 21, 4, 5, 67, -17, 9⟩, by simp, Or.inl ⟨h1g, h3⟩⟩
      · by_cases h3e : z = 5 / 3
        · exact ⟨⟨5/3, 5/3, 5, 3, 22, 5, 5, 56, -11, 8⟩, by simp, Or.inr ⟨rfl, h3e⟩⟩
        · have h3g : (5 : ℚ) / 3 < z := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h3e)
          by_cases h4 : z < 7 / 4
          · exact ⟨⟨5/3, 7/4, 5, 3, 21, 5, 5, 64, -18, 7⟩, by simp, Or.inl ⟨h3g, h4⟩⟩
          · by_cases h4e : z = 7 / 4
            · exact ⟨⟨7/4, 7/4, 5, 3, 21, 5, 4, 57, -11, 7⟩, by simp, Or.inr ⟨rfl, h4e⟩⟩
            · have h4g : (7 : ℚ) / 4 < z := lt_of_le_of_ne (le_of_not_gt h4) (Ne.symm h4e)
              by_cases h5 : z < 11 / 6
              · exact ⟨⟨7/4, 11/6, 5, 3, 21, 5, 4, 57, -11, 7⟩, by simp, Or.inl ⟨h4g, h5⟩⟩
              · by_cases h5e : z = 11 / 6
                · exact ⟨⟨11/6, 11/6, 5, 3, 20, 5, 4, 64, -17, 6⟩, by simp, Or.inr ⟨rfl, h5e⟩⟩
                · have h5g : (11 : ℚ) / 6 < z := lt_of_le_of_ne (le_of_not_gt h5) (Ne.symm h5e)
                  by_cases h6 : z < 2
                  · exact ⟨⟨11/6, 2, 5, 3, 21, 6, 3, 52, -8, 7⟩, by simp, Or.inl ⟨h5g, h6⟩⟩
                  · have h6g : (2 : ℚ) < z := lt_of_le_of_ne (le_of_not_gt h6) (Ne.symm h2)
                    by_cases h7 : z < 9 / 4
                    · exact ⟨⟨2, 9/4, 5, 3, 17, 5, 2, 45, -7, 5⟩, by simp, Or.inl ⟨h6g, h7⟩⟩
                    · by_cases h7e : z = 9 / 4
                      · exact ⟨⟨9/4, 9/4, 5, 3, 15, 6, 2, 23, -3, 3⟩, by simp, Or.inr ⟨rfl, h7e⟩⟩
                      · have h7g : (9 : ℚ) / 4 < z := lt_of_le_of_ne (le_of_not_gt h7) (Ne.symm h7e)
                        exact ⟨⟨9/4, 5/2, 5, 3, 15, 6, 2, 32, -7, 3⟩, by simp, Or.inl ⟨h7g, hr⟩⟩

/-- Converse: every slope inside any of the 12 cells lies in `(4/3, 5/2) \ {2}`. -/
theorem fiveThree_in_range {c : SlopeCase} (hc : c ∈ fiveThreeCases)
    {z : ℚ} (hz : InSlopeCell c.left c.right z) :
    (4 : ℚ) / 3 < z ∧ z < 5 / 2 ∧ z ≠ 2 := by
  unfold fiveThreeCases at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with ⟨ha, hb⟩ | ⟨hab, hza⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Adjacent cells satisfy the exact seam property of `check-five-three-differential.py`:
equal endpoints, and every seam is a singleton cell except the excluded integer slope `2`. -/
def fiveThreeAdjacentOk : Bool :=
  let pairs := fiveThreeCases.zip fiveThreeCases.tail
  pairs.all fun (p, q) =>
    decide (p.right = q.left ∧ (p.left = p.right ∨ q.left = q.right ∨ q.left = 2))

theorem fiveThree_adjacent_ok : fiveThreeAdjacentOk = true := by decide +kernel

/-- Purely rational disjointness test for two slope cells (open interval or singleton). -/
def cellsDisjoint (c₁ c₂ : SlopeCase) : Prop :=
  c₁.right < c₂.left ∨ c₂.right < c₁.left ∨
    (c₁.right = c₂.left ∧ (c₁.left < c₁.right ∨ c₂.left < c₂.right)) ∨
    (c₂.right = c₁.left ∧ (c₁.left < c₁.right ∨ c₂.left < c₂.right))

instance (c₁ c₂ : SlopeCase) : Decidable (cellsDisjoint c₁ c₂) :=
  inferInstanceAs (Decidable (
    c₁.right < c₂.left ∨ c₂.right < c₁.left ∨
      (c₁.right = c₂.left ∧ (c₁.left < c₁.right ∨ c₂.left < c₂.right)) ∨
      (c₂.right = c₁.left ∧ (c₁.left < c₁.right ∨ c₂.left < c₂.right))))

theorem cellsDisjoint_sound {c₁ c₂ : SlopeCase} (hd : cellsDisjoint c₁ c₂) (z : ℚ) :
    ¬ (InSlopeCell c₁.left c₁.right z ∧ InSlopeCell c₂.left c₂.right z) := by
  intro ⟨h1, h2⟩
  rcases h1 with ⟨ha1, hb1⟩ | ⟨hab1, hza1⟩ <;>
  rcases h2 with ⟨ha2, hb2⟩ | ⟨hab2, hza2⟩ <;>
  rcases hd with h | h | ⟨he, ho | ho⟩ | ⟨he, ho | ho⟩ <;>
  linarith

theorem fiveThree_pairwise_disjoint_dec :
    fiveThreeCases.Pairwise (fun c₁ c₂ => decide (cellsDisjoint c₁ c₂) = true) := by
  decide +kernel

/-- The 12 slope cells are pairwise disjoint. -/
theorem fiveThree_pairwise_disjoint :
    fiveThreeCases.Pairwise (fun c₁ c₂ =>
      ∀ z : ℚ, ¬ (InSlopeCell c₁.left c₁.right z ∧ InSlopeCell c₂.left c₂.right z)) :=
  fiveThree_pairwise_disjoint_dec.imp fun h z => cellsDisjoint_sound (of_decide_eq_true h) z

end SlopeCoverage

section SupportAndDominance

/-- Support, degree, and parity restrictions matching `jet-first.tex` and `grid_interpolation.py`. -/
def AllowedSupport (c : SlopeCase) (m : Mono3) : Prop :=
  m.s ≤ c.n ∧
  m.v ≤ 2 * c.V + (c.C.emod 2).toNat ∧
  m.weightE c.k % 2 = c.E % 2 ∧
  m.weightH c.l % 2 = c.C % 2

/-- A strictly lower monomial: allowed support plus exact affine dominance certificate
over the entire cell. -/
def IsLowerMono (c : SlopeCase) (m : Mono3) : Prop :=
  AllowedSupport c m ∧
  AffineCertificate c.left c.right
    ((c.E : ℚ) - (m.weightE c.k : ℚ))
    ((c.C : ℚ) - (m.weightH c.l : ℚ))

theorem topMono53_allowed {c : SlopeCase} (hv : c.valid53) :
    AllowedSupport c (topMono53 c) := by
  have hw := topMono53_weights hv
  have hb := topMono53_bounds hv
  exact ⟨hb.1, hb.2.2, by rw [hw.1], by rw [hw.2]⟩

theorem topMono53_not_lower {c : SlopeCase} (hv : c.valid53) :
    ¬ IsLowerMono c (topMono53 c) := by
  intro ⟨_, hc⟩
  have hw := topMono53_weights hv
  obtain ⟨_, _, hs⟩ := hc
  rw [hw.1, hw.2] at hs
  norm_num at hs

/-- Strict first inequality of `eq:firstweights` throughout the cell. -/
theorem isLowerMono_dominant {c : SlopeCase} {m : Mono3} (hm : IsLowerMono c m)
    {z : ℚ} (hz : InSlopeCell c.left c.right z) :
    (m.weightE c.k : ℚ) + z * (m.weightH c.l : ℚ) < (c.E : ℚ) + z * (c.C : ℚ) :=
  leadingDominance hm.2 hz

/-- Both strict inequalities of `eq:firstweights` for every `(5, 3)` row and slope in its cell. -/
theorem fiveThree_weight_chain {c : SlopeCase} (hc : c ∈ fiveThreeCases)
    {z : ℚ} (hz : InSlopeCell c.left c.right z) :
    (c.E : ℚ) + z * (c.C : ℚ) <
      ((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - (c.l : ℚ) * c.B * z ∧
    ∀ m : Mono3, IsLowerMono c m →
      (m.weightE c.k : ℚ) + z * (m.weightH c.l : ℚ) < (c.E : ℚ) + z * (c.C : ℚ) := by
  refine ⟨?_, fun m hm => isLowerMono_dominant hm hz⟩
  have h := fiveThreeMargin hc hz
  linarith only [h]

/-- Exact equivalence between `IsLowerMono` and the parity/endpoint integer bounds
used in `evidence/grid_interpolation.py` for `(k, l) = (5, 3)`. -/
theorem isLowerMono53_iff_gridBounds {c : SlopeCase} (hv : c.valid53) (m : Mono3) :
    IsLowerMono c m ↔
      m.s ≤ c.n ∧
      m.v ≤ 2 * c.V + (c.C.emod 2).toNat ∧
      (m.u : ℤ) % 2 = (c.E - 4 * (m.s : ℤ)) % 2 ∧
      (m.v : ℤ) % 2 = (c.C + 2 * (m.s : ℤ)) % 2 ∧
      (let v0 : ℤ := c.C + 2 * (m.s : ℤ)
       let u0 : ℤ := c.E - 4 * (m.s : ℤ)
       let z : ℚ := if (m.v : ℤ) ≤ v0 then c.left else c.right
       let strict : ℚ := if c.left = c.right ∨ (m.v : ℤ) = v0 then 1 else 0
       if strict = 1 then
         0 < ((u0 : ℚ) - (m.u : ℚ)) + z * ((v0 : ℚ) - (m.v : ℚ))
       else
         0 ≤ ((u0 : ℚ) - (m.u : ℚ)) + z * ((v0 : ℚ) - (m.v : ℚ))) := by
  obtain ⟨hk, hl, _, hab, _, _, _, _, _, _, _, _, _⟩ := hv
  have he : (c.E : ℚ) - (m.weightE c.k : ℚ) = ((c.E - 4 * (m.s : ℤ) : ℤ) : ℚ) - (m.u : ℚ) := by
    unfold Mono3.weightE
    rw [hk]
    push_cast
    ring
  have hh : (c.C : ℚ) - (m.weightH c.l : ℚ) = ((c.C + 2 * (m.s : ℤ) : ℤ) : ℚ) - (m.v : ℚ) := by
    unfold Mono3.weightH
    rw [hl]
    push_cast
    ring
  have hpe : (m.weightE c.k % 2 = c.E % 2) ↔ (m.u : ℤ) % 2 = (c.E - 4 * (m.s : ℤ)) % 2 := by
    unfold Mono3.weightE
    rw [hk]
    omega
  have hph : (m.weightH c.l % 2 = c.C % 2) ↔ (m.v : ℤ) % 2 = (c.C + 2 * (m.s : ℤ)) % 2 := by
    unfold Mono3.weightH
    rw [hl]
    omega
  unfold IsLowerMono AllowedSupport AffineCertificate
  rw [he, hh, hpe, hph]
  have hcore :
      (0 ≤ ((c.E - 4 * (m.s : ℤ) : ℤ) : ℚ) - (m.u : ℚ) +
          (((c.C + 2 * (m.s : ℤ) : ℤ) : ℚ) - (m.v : ℚ)) * c.left ∧
       0 ≤ ((c.E - 4 * (m.s : ℤ) : ℤ) : ℚ) - (m.u : ℚ) +
          (((c.C + 2 * (m.s : ℤ) : ℤ) : ℚ) - (m.v : ℚ)) * c.right ∧
       0 < (((c.E - 4 * (m.s : ℤ) : ℤ) : ℚ) - (m.u : ℚ) +
              (((c.C + 2 * (m.s : ℤ) : ℤ) : ℚ) - (m.v : ℚ)) * c.left) +
           (((c.E - 4 * (m.s : ℤ) : ℤ) : ℚ) - (m.u : ℚ) +
              (((c.C + 2 * (m.s : ℤ) : ℤ) : ℚ) - (m.v : ℚ)) * c.right)) ↔
      (let v0 : ℤ := c.C + 2 * (m.s : ℤ)
       let u0 : ℤ := c.E - 4 * (m.s : ℤ)
       let z : ℚ := if (m.v : ℤ) ≤ v0 then c.left else c.right
       let strict : ℚ := if c.left = c.right ∨ (m.v : ℤ) = v0 then 1 else 0
       if strict = 1 then
         0 < ((u0 : ℚ) - (m.u : ℚ)) + z * ((v0 : ℚ) - (m.v : ℚ))
       else
         0 ≤ ((u0 : ℚ) - (m.u : ℚ)) + z * ((v0 : ℚ) - (m.v : ℚ))) := by
    dsimp only
    set v0 : ℤ := c.C + 2 * (m.s : ℤ)
    set u0 : ℤ := c.E - 4 * (m.s : ℤ)
    set f : ℚ := (u0 : ℚ) - (m.u : ℚ)
    set g : ℚ := (v0 : ℚ) - (m.v : ℚ)
    by_cases heq : c.left = c.right
    · rw [heq]
      simp only [true_or, ↓reduceIte, ite_self, mul_comm c.right g]
      constructor
      · intro ⟨_, _, hs⟩; linarith
      · intro hp; exact ⟨hp.le, hp.le, by linarith⟩
    · have hlt : c.left < c.right := lt_of_le_of_ne hab heq
      by_cases hvle : (m.v : ℤ) ≤ v0
      · by_cases hveq : (m.v : ℤ) = v0
        · have hg0 : g = 0 := by
            change (v0 : ℚ) - (m.v : ℚ) = 0
            exact_mod_cast (sub_eq_zero.mpr hveq.symm)
          simp only [hveq, or_true, ↓reduceIte, hg0, zero_mul, mul_zero, add_zero]
          constructor
          · intro ⟨_, _, hs⟩; linarith
          · intro hp; exact ⟨hp.le, hp.le, by linarith⟩
        · have hvlt : (m.v : ℤ) < v0 := lt_of_le_of_ne hvle hveq
          have hgpos : 0 < g := by
            change 0 < (v0 : ℚ) - (m.v : ℚ)
            exact_mod_cast (sub_pos.mpr hvlt)
          have hdiff : g * c.left < g * c.right := mul_lt_mul_of_pos_left hlt hgpos
          simp only [hvle, heq, hveq, or_self, ↓reduceIte, zero_ne_one]
          constructor
          · intro ⟨h1, _, _⟩; linarith
          · intro h1; exact ⟨by linarith, by linarith, by linarith⟩
      · have hvgt : v0 < (m.v : ℤ) := lt_of_not_ge hvle
        have hveq : (m.v : ℤ) ≠ v0 := ne_of_gt hvgt
        have hgneg : g < 0 := by
          change (v0 : ℚ) - (m.v : ℚ) < 0
          exact_mod_cast (sub_neg.mpr hvgt)
        have hdiff : g * c.right < g * c.left := mul_lt_mul_of_neg_left hlt hgneg
        simp only [hvle, heq, hveq, or_self, ↓reduceIte, zero_ne_one]
        constructor
        · intro ⟨_, h2, _⟩; linarith
        · intro h2; exact ⟨by linarith, by linarith, by linarith⟩
  tauto

/-- Necessary upper bound on `v` matching `vmax = C + 2*s + E // b` in `grid_interpolation.py`. -/
theorem isLowerMono53_v_le_bound {c : SlopeCase} (hv : c.valid53) {m : Mono3}
    (hm : IsLowerMono c m) :
    (m.v : ℚ) ≤ (c.C : ℚ) + 2 * (m.s : ℚ) + (c.E : ℚ) / c.right := by
  obtain ⟨hk, hl, hpos, hab, _, _, _, _, _, _, _, _, _⟩ := hv
  have hrb : 0 < c.right := lt_of_lt_of_le hpos hab
  have hb := hm.2.2.1
  have he : (c.E : ℚ) - (m.weightE c.k : ℚ) = (c.E : ℚ) - (m.u : ℚ) - 4 * (m.s : ℚ) := by
    unfold Mono3.weightE; rw [hk]; push_cast; ring
  have hh : (c.C : ℚ) - (m.weightH c.l : ℚ) = (c.C : ℚ) + 2 * (m.s : ℚ) - (m.v : ℚ) := by
    unfold Mono3.weightH; rw [hl]; push_cast; ring
  rw [he, hh] at hb
  have hu : (0 : ℚ) ≤ (m.u : ℚ) := Nat.cast_nonneg _
  have hs : (0 : ℚ) ≤ (m.s : ℚ) := Nat.cast_nonneg _
  have hmul : c.right * ((m.v : ℚ) - ((c.C : ℚ) + 2 * (m.s : ℚ))) ≤ (c.E : ℚ) := by
    nlinarith
  have hdiv : (m.v : ℚ) - ((c.C : ℚ) + 2 * (m.s : ℚ)) ≤ (c.E : ℚ) / c.right :=
    (le_div_iff₀' hrb).mpr hmul
  linarith

end SupportAndDominance

section DivisorMargin

/-- Per-pole coefficient appearing on the right-hand side of `eq:firstdivisor`. -/
def poleMargin (c : SlopeCase) (z : ℚ) : ℚ :=
  (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) - z * ((c.l : ℚ) * c.B + c.C)

/-- Exact identity relating the global pole-order sum to total degrees `M = ∑ m_q`, `D = ∑ d_q`. -/
theorem sum_poleMargin_eq {α : Type*} (P : Finset α) (c : SlopeCase)
    (m d : α → ℕ) (hm : ∀ q ∈ P, 0 < m q) :
    ∑ q ∈ P, (m q : ℚ) * poleMargin c ((d q : ℚ) / (m q : ℚ)) =
      (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) * (∑ q ∈ P, (m q : ℚ)) -
        ((c.l : ℚ) * c.B + c.C) * (∑ q ∈ P, (d q : ℚ)) := by
  have hterm : ∀ q ∈ P,
      (m q : ℚ) * poleMargin c ((d q : ℚ) / (m q : ℚ)) =
        (((c.k : ℚ) - 1) * c.n - (c.k : ℚ) * c.A - c.E) * (m q : ℚ) -
          ((c.l : ℚ) * c.B + c.C) * (d q : ℚ) := by
    intro q hq
    have hm0 : (m q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hm q hq))
    unfold poleMargin
    field_simp [hm0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Strict positivity of the summed divisor margin for any nonempty common-pole set
whose per-pole slope ratios all lie in the certified cell (ratios may vary by pole). -/
theorem fiveThree_divisorMargin_pos {α : Type*} {P : Finset α} (hP : P.Nonempty)
    {c : SlopeCase} (hc : c ∈ fiveThreeCases)
    (m d : α → ℕ) (hm : ∀ q ∈ P, 0 < m q)
    (hz : ∀ q ∈ P, InSlopeCell c.left c.right ((d q : ℚ) / (m q : ℚ))) :
    0 < ∑ q ∈ P, (m q : ℚ) * poleMargin c ((d q : ℚ) / (m q : ℚ)) := by
  apply Finset.sum_pos
  · intro q hq
    exact mul_pos (Nat.cast_pos.mpr (hm q hq)) (fiveThreeMargin hc (hz q hq))
  · exact hP

/-- Exact accounting between local common-pole orders `m_q ((k-1)n - E - z_q C₀) - n`
and the shared-mark cap `A k M + B l D`. -/
theorem poleOrder_accounting {α : Type*} (P : Finset α) (c : SlopeCase)
    (m d : α → ℕ) (hm : ∀ q ∈ P, 0 < m q) :
    (∑ q ∈ P,
        ((m q : ℚ) * (((c.k : ℚ) - 1) * c.n - c.E - ((d q : ℚ) / (m q : ℚ)) * c.C) - c.n)) -
      ((c.A : ℚ) * c.k * (∑ q ∈ P, (m q : ℚ)) + (c.B : ℚ) * c.l * (∑ q ∈ P, (d q : ℚ))) =
    (∑ q ∈ P, (m q : ℚ) * poleMargin c ((d q : ℚ) / (m q : ℚ))) - (c.n : ℚ) * P.card := by
  rw [sum_poleMargin_eq P c m d hm]
  have hterm : ∀ q ∈ P,
      (m q : ℚ) * (((c.k : ℚ) - 1) * c.n - c.E - ((d q : ℚ) / (m q : ℚ)) * c.C) =
        (((c.k : ℚ) - 1) * c.n - c.E) * (m q : ℚ) - c.C * (d q : ℚ) := by
    intro q hq
    have hm0 : (m q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hm q hq))
    field_simp [hm0]
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

end DivisorMargin

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.topS_spec
#print axioms Conjectures.Erdos.P931.fiveThreeCases_length
#print axioms Conjectures.Erdos.P931.fiveThreeCases_all_valid
#print axioms Conjectures.Erdos.P931.fiveThree_valid
#print axioms Conjectures.Erdos.P931.fiveThreeCases_map_topMono
#print axioms Conjectures.Erdos.P931.topMono53_weights
#print axioms Conjectures.Erdos.P931.topMono53_bounds
#print axioms Conjectures.Erdos.P931.fiveThree_cover
#print axioms Conjectures.Erdos.P931.fiveThree_in_range
#print axioms Conjectures.Erdos.P931.fiveThree_adjacent_ok
#print axioms Conjectures.Erdos.P931.fiveThree_pairwise_disjoint
#print axioms Conjectures.Erdos.P931.topMono53_allowed
#print axioms Conjectures.Erdos.P931.topMono53_not_lower
#print axioms Conjectures.Erdos.P931.isLowerMono_dominant
#print axioms Conjectures.Erdos.P931.fiveThree_weight_chain
#print axioms Conjectures.Erdos.P931.isLowerMono53_iff_gridBounds
#print axioms Conjectures.Erdos.P931.isLowerMono53_v_le_bound
#print axioms Conjectures.Erdos.P931.sum_poleMargin_eq
#print axioms Conjectures.Erdos.P931.fiveThree_divisorMargin_pos
#print axioms Conjectures.Erdos.P931.poleOrder_accounting

