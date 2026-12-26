module
public import Conjectures.Erdos.P931.FourThreeFieldEntryDefs

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem bridgeEtaFactor (i : ℕ) (hi : i=1 ∨ i=3) :
    ((bridgeEta i * bridgeEta i / 8 : ℤ):K) =
      ((bridgeEta i : ℤ):K)*((bridgeEta i / 8 : ℤ):K) := by
  rcases hi with rfl | rfl <;> norm_num [bridgeEta]

theorem bridgeScale_ne (n i x c f : ℕ) (hi : i=1 ∨ i=3) (hx : 0<x) :
    (bridgeScale n i x c f : K) ≠ 0 := by
  have hx' : (x:K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have he : ((bridgeEta i / 8 : ℤ):K) ≠ 0 := by
    rcases hi with rfl | rfl <;> norm_num [bridgeEta]
  have hf : ((bridgeEta i * bridgeEta i / 8 : ℤ):K) ≠ 0 := by
    rcases hi with rfl | rfl <;> norm_num [bridgeEta]
  unfold bridgeScale
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ he))
    (pow_ne_zero _ hf)

theorem bridgeIntegerEntry_to_field (n V i r m : ℕ) (mid : Bool)
    (x y c f u v s t : ℕ) (hi : i=1 ∨ i=3) (hx : 0<x)
    (hcol : s+3*t ≤ n) :
    ((bridgeRowEntry n V i r m mid x y c f u v s t : ℤ):K) =
      bridgeScale n i x c f * bridgeUnscaledEntry V i r m mid x y c f u v s t := by
  let η : ℤ := bridgeEta i
  let a : K := ((η/8 : ℤ):K)
  let b : K := ((η*η/8 : ℤ):K)
  let yy : ℤ := bridgeSignedY mid y
  let p := v/2
  have hb : b = (η:K)*a := bridgeEtaFactor i hi
  have hx' : (x:K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  by_cases hp : p ≤ m
  · by_cases hz : bridgeXZValid r c f u s t
    · obtain ⟨hr,hf,hl,ht⟩ := hz
      have hz' : bridgeXZValid r c f u s t := ⟨hr,hf,hl,ht⟩
      have hcond : r ≤ u ∧ v/2 ≤ m ∧ f ≤ t ∧ t-f ≤ c ∧ c ≤ s+t-f :=
        ⟨hr,hp,hf,hl,ht⟩
      unfold bridgeRowEntry bridgeUnscaledEntry bridgeBernsteinWeight bridgeXZEntry
      dsimp only
      rw [ite_eq_left hcond, ite_eq_left (show v/2 ≤ m from hp), ite_eq_left hz']
      push_cast
      have hyy : (yy:K) = (if mid = true then -2*(y:K) else (y:K)) := by
        cases mid <;> simp [yy,bridgeSignedY]
      rw [← hyy]
      change
        (u.choose r : K)*(i:K)^(u-r)*4^p*((V-p).choose (m-p):K) *
          a^s*b^t*(t.choose f:K)*(s.choose (c+f-t):K)*
          (yy:K)^(s+t-c-f)*(x:K)^(n-s-2*t+2*f) =
        (x:K)^(n-c)*a^c*b^f *
          (4^p*((V-p).choose (m-p):K) *
            ((u.choose r:K)*(i:K)^(u-r)*(t.choose f:K)*
              (s.choose (c+f-t):K)*(a*(yy:K)/(x:K))^(s+t-c-f)*
              ((η:K)/(x:K))^(t-f)))
      rw [hb]
      have he := bridgeResidueScale (η:K) a (x:K) (yy:K) hx' hcol hf hl ht
      let P : K := (u.choose r : K)*(i:K)^(u-r)*4^p*
        ((V-p).choose (m-p):K)*(t.choose f:K)*(s.choose (c+f-t):K)
      calc
        _ = P * (a^s*((η:K)*a)^t*(yy:K)^(s+t-c-f)*(x:K)^(n-s-2*t+2*f)) := by
          dsimp [P]
          ring
        _ = P * ((x:K)^(n-c)*a^c*((η:K)*a)^f *
            ((a*(yy:K)/(x:K))^(s+t-c-f)*((η:K)/(x:K))^(t-f))) := by rw [he]
        _ = _ := by dsimp [P]; ring
    · have hcond : ¬(r ≤ u ∧ v/2 ≤ m ∧ f ≤ t ∧ t-f ≤ c ∧ c ≤ s+t-f) :=
        fun h => hz ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
      unfold bridgeRowEntry bridgeUnscaledEntry bridgeXZEntry
      dsimp only
      rw [ite_eq_right hcond, ite_eq_right hz]
      simp
  · have hcond : ¬(r ≤ u ∧ v/2 ≤ m ∧ f ≤ t ∧ t-f ≤ c ∧ c ≤ s+t-f) :=
      fun h => hp h.2.1
    unfold bridgeRowEntry bridgeUnscaledEntry bridgeBernsteinWeight
    dsimp only
    rw [ite_eq_right hcond, ite_eq_right (show ¬v/2 ≤ m from hp)]
    simp

/-- True positive label of this row branch. -/
def bridgeLateLabel (mid : Bool) : K := if mid then 0 else 2

theorem bridgeCentres_actual (i : ℕ) (mid : Bool) (x y : ℕ)
    (hi : i=1 ∨ i=3) (hx : 0<x) :
    (bridgeResidueCentre i mid x y : K) =
      (y:K)*(4*(i:K)^3-20*(i:K))/((x:K)*(3*(bridgeLateLabel mid : K)^2-4)) ∧
    (bridgeResidueSlope i x : K) = (4*(i:K)^3-20*(i:K))/(x:K) := by
  have hx' : (x:K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  rcases hi with rfl | rfl <;> cases mid <;>
    norm_num [bridgeResidueCentre,bridgeResidueSlope,bridgeEta,bridgeSignedY,bridgeLateLabel] <;>
    field_simp [hx'] <;> ring

/- Removing a common nonzero scale from the entire normalized row. -/
omit [CharZero K] in
theorem bridgeUnscaleSum {ι : Type*} [Fintype ι] (w scaled raw : ι → K)
    (scaledTop rawTop scale : K) (hs : scale ≠ 0)
    (he : ∀ k, scaled k=scale*raw k) (ht : scaledTop=scale*rawTop)
    (h : (∑ k, w k*scaled k)+scaledTop=0) :
    (∑ k, w k*raw k)+rawTop=0 := by
  have heq : scale*((∑ k, w k*raw k)+rawTop) =
      (∑ k, w k*scaled k)+scaledTop := by
    rw [mul_add, Finset.mul_sum, ← ht]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [he k]
    ring
  exact (mul_eq_zero.mp (heq.trans h)).resolve_left hs

#print axioms bridgeEtaFactor
#print axioms bridgeScale_ne
#print axioms bridgeIntegerEntry_to_field
#print axioms bridgeCentres_actual
#print axioms bridgeUnscaleSum

end Conjectures.Erdos.P931.FourThree
