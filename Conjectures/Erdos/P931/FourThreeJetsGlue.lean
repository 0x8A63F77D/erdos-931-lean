module
public import Conjectures.Erdos.P931.FourThreeRawTaylorGlue
public import Conjectures.Erdos.P931.FourThreeFieldEntry
public import Conjectures.Erdos.P931.FourThreeBernsteinRecovery
public import Conjectures.Erdos.P931.FourThreeZeta

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ι : Type*}

/-- Actual Bernstein row predicate: the two basis-dependent Y orders are
epsilon+2*m and V-m. No restrictions on degree, genus, or rationality
of the shared multiplicities are added here. -/
def BridgeRows (A B V ε : ℕ) (s : Finset ι) (w : ι → K) (a : ι → Col n) : Prop :=
  ∀ i : ℕ, (i=1 ∨ i=3) → ∀ r m : ℕ, m ≤ V →
    ∀ mid : Bool, ∀ x y : ℕ, 0<x → 0<y → Nat.Coprime x y →
    ∀ c f : ℕ, c+2*f+(A+r)*x+(B+(if mid then ε+2*m else V-m))*y<n →
    ∑ k ∈ s, w k * bridgeUnscaledEntry V i r m mid x y c f
      (a k).u (a k).v (a k).s (a k).t = 0

def BridgeScaledRows (A B V ε : ℕ) (s : Finset ι) (w : ι → K) (a : ι → Col n) : Prop :=
  ∀ i : ℕ, (i=1 ∨ i=3) → ∀ r m : ℕ, m ≤ V →
    ∀ mid : Bool, ∀ x y : ℕ, 0<x → 0<y → Nat.Coprime x y →
    ∀ c f : ℕ, c+2*f+(A+r)*x+(B+(if mid then ε+2*m else V-m))*y<n →
    ∑ k ∈ s, w k * ((bridgeRowEntry n V i r m mid x y c f
      (a k).u (a k).v (a k).s (a k).t : ℤ):K) = 0

theorem bridgeRows_of_scaled (A B V ε : ℕ) (s : Finset ι) (w : ι → K)
    (a : ι → Col n) (h : BridgeScaledRows A B V ε s w a) :
    BridgeRows A B V ε s w a := by
  intro i hi r m hm mid x y hx hy cp c f hw
  have hz := h i hi r m hm mid x y hx hy cp c f hw
  have hne : (bridgeScale n i x c f : K) ≠ 0 := bridgeScale_ne n i x c f hi hx
  have hsum : bridgeScale n i x c f *
      (∑ k∈s, w k*bridgeUnscaledEntry V i r m mid x y c f
        (a k).u (a k).v (a k).s (a k).t) =
      ∑ k∈s, w k*((bridgeRowEntry n V i r m mid x y c f
        (a k).u (a k).v (a k).s (a k).t:ℤ):K) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [bridgeIntegerEntry_to_field n V i r m mid x y c f
      (a k).u (a k).v (a k).s (a k).t hi hx (a k).bound]
    ring
  exact (mul_eq_zero.mp (hsum.trans hz)).resolve_left hne

/-- Every positive-label true Taylor condition follows from the
Bernstein rows. The key is monotonicity in the actual Y Taylor order:
basis terms whose minimum order exceeds that order have zero coefficient. -/
theorem taylorPositive_of_bridgeRows (A B V ε : ℕ) (s : Finset ι)
    (w : ι → K) (a : ι → Col n)
    (hshape : ∀ k∈s, (a k).v/2≤V ∧ (a k).v=ε+2*((a k).v/2))
    (hrows : BridgeRows A B V ε s w a)
    (i : ℕ) (hi : i=1 ∨ i=3) (mid : Bool)
    (x y : ℕ) (hx : 0<x) (hy : 0<y) (cp : Nat.Coprime x y)
    (l : Index) (hwt : l.c+2*l.f+(A+l.r)*x+(B+l.d)*y<n) :
    taylor s w a (i:K) (bridgeLateLabel mid)
      (bridgeActualCentre (i:K) (bridgeLateLabel mid) x y)
      (bridgeActualSlope (i:K) x) l = 0 := by
  let J : K := bridgeLateLabel mid
  let z : K := bridgeResidueCentre i mid x y
  let h : K := bridgeResidueSlope i x
  have hc := bridgeCentres_actual (K:=K) i mid x y hi hx
  have hz : bridgeActualCentre (i:K) J x y = z := hc.1.symm
  have hh : bridgeActualSlope (i:K) x = h := hc.2.symm
  change taylor s w a (i:K) J (bridgeActualCentre (i:K) J x y)
    (bridgeActualSlope (i:K) x) l=0
  rw [hz,hh,taylor_eq_rawEntries]
  let β (m : ℕ) : K := (bridgeBernsteinBasis J ε V m).coeff l.d
  let E (m : ℕ) (k : ι) : K :=
    bridgeUnscaledEntry V i l.r m mid x y l.c l.f
      (a k).u (a k).v (a k).s (a k).t
  have hent (k : ι) (hk : k ∈ s) :
      rawTaylorEntry (i:K) J z h (a k) l =
        ∑ m∈range (V+1), β m * E m k := by
    obtain ⟨hp,hv⟩ := hshape k hk
    have hycoeff : bridgeLabelBin (a k).v l.d J =
        ∑ m∈range (V+1), (bridgeBernsteinWeight V ((a k).v/2) m : K)*β m := calc
      _ = bridgeLabelBin (ε+2*((a k).v/2)) l.d J :=
        congrArg (fun v => bridgeLabelBin v l.d J) hv
      _ = _ := bridgeBernsteinCoeff J ε V ((a k).v/2) l.d hp
    rw [rawTaylorEntry_factor,hycoeff,sum_mul]
    apply sum_congr rfl
    intro m _
    dsimp [E,bridgeUnscaledEntry,z,h]
    ring
  calc
    _ = ∑ k∈s, ∑ m∈range (V+1), β m * (w k * E m k) := by
      apply sum_congr rfl
      intro k hk
      rw [hent k hk,mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    _ = ∑ m∈range (V+1), ∑ k∈s, β m * (w k * E m k) := by rw [sum_comm]
    _ = ∑ m∈range (V+1), β m * (∑ k∈s, w k * E m k) := by
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
    _ = 0 := by
      apply sum_eq_zero
      intro m hm
      have hmV : m ≤ V := by
        have := mem_range.mp hm
        omega
      by_cases hd : (if mid then ε+2*m else V-m) ≤ l.d
      · have hle := Nat.mul_le_mul_right y (Nat.add_le_add_left hd B)
        have hlow : l.c+2*l.f+(A+l.r)*x+
            (B+(if mid then ε+2*m else V-m))*y<n := by omega
        have hsum := hrows i hi l.r m hmV mid x y hx hy cp l.c l.f hlow
        change (∑ k∈s, w k * E m k) = 0 at hsum
        rw [hsum,mul_zero]
      · have hzero : β m=0 := by
          cases mid
          · have hd' : l.d < V-m := lt_of_not_ge hd
            simpa [β,J,bridgeLateLabel] using bridgeBernsteinEndZero (K:=K) ε V m l.d hd'
          · have hd' : l.d < ε+2*m := lt_of_not_ge hd
            simpa [β,J,bridgeLateLabel] using bridgeBernsteinMidZero (K:=K) ε V m l.d hd'
        rw [hzero,zero_mul]

variable [DecidableEq K]

/-- The original full twelve-label jets predicate, with arbitrary shared
multiplicities, follows from exact transformed matrix row conditions. -/
theorem jets_of_bridgeRows (A B V ε : ℕ) (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (hshape : ∀ k∈s, (a k).v/2≤V ∧ (a k).v=ε+2*((a k).v/2))
    (hearly : ∀ k∈s, ((a k).u+(a k).s)%2=0)
    (hrows : BridgeRows A B V ε s w a) :
    jets A B s w a := by
  intro i hi j hj x y hx hy cp l _ hwt
  change taylor s w a i j (bridgeActualCentre i j x y) (bridgeActualSlope i x) l=0
  have hl : ∀ k∈s, (a k).v%2=ε%2 := by
    intro k hk
    have he := (hshape k hk).2
    omega
  have hi' : i = -3 ∨ i = -1 ∨ i = 1 ∨ i = 3 := by simpa [early] using hi
  have hj' : j = -2 ∨ j = 0 ∨ j = 2 := by simpa [late] using hj
  obtain ⟨ip, hip, hiSign⟩ : ∃ ip : ℕ, (ip=1∨ip=3) ∧ (i=(ip:K) ∨ i= -(ip:K)) := by
    rcases hi' with hh | hh | hh | hh
    · exact ⟨3, Or.inr rfl, Or.inr (by simpa using hh)⟩
    · exact ⟨1, Or.inl rfl, Or.inr (by simpa using hh)⟩
    · exact ⟨1, Or.inl rfl, Or.inl (by simpa using hh)⟩
    · exact ⟨3, Or.inr rfl, Or.inl (by simpa using hh)⟩
  obtain ⟨mid,hjSign⟩ : ∃ mid : Bool, j=(bridgeLateLabel mid:K) ∨ j= -(bridgeLateLabel mid:K) := by
    rcases hj' with hh | hh | hh
    · exact ⟨false,Or.inr (by simpa [bridgeLateLabel] using hh)⟩
    · exact ⟨true,Or.inl (by simpa [bridgeLateLabel] using hh)⟩
    · exact ⟨false,Or.inl (by simpa [bridgeLateLabel] using hh)⟩
  let J : K := bridgeLateLabel mid
  have hp := taylorPositive_of_bridgeRows A B V ε s w a hshape hrows ip hip mid x y hx hy cp l hwt
  change taylor s w a (ip:K) J (bridgeActualCentre (ip:K) J x y)
    (bridgeActualSlope (ip:K) x) l=0 at hp
  have hnJ : taylor s w a (ip:K) (-J) (bridgeActualCentre (ip:K) (-J) x y)
      (bridgeActualSlope (ip:K) x) l=0 := by
    rw [taylorActualLateReflect s w a (ip:K) J x y l ε hl,hp,mul_zero]
  have hnI : taylor s w a (-(ip:K)) J (bridgeActualCentre (-(ip:K)) J x y)
      (bridgeActualSlope (-(ip:K)) x) l=0 := by
    rw [taylorActualEarlyReflect s w a (ip:K) J x y l hearly,hp,mul_zero]
  have hnIJ : taylor s w a (-(ip:K)) (-J) (bridgeActualCentre (-(ip:K)) (-J) x y)
      (bridgeActualSlope (-(ip:K)) x) l=0 := by
    rw [taylorActualEarlyReflect s w a (ip:K) (-J) x y l hearly,hnJ,mul_zero]
  rcases hiSign with hi | hi <;> rcases hjSign with hj | hj
  · rw [hi,hj]; exact hp
  · rw [hi,hj]; exact hnJ
  · rw [hi,hj]; exact hnI
  · rw [hi,hj]; exact hnIJ

theorem jets_of_scaledRows (A B V ε : ℕ) (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (hshape : ∀ k∈s, (a k).v/2≤V ∧ (a k).v=ε+2*((a k).v/2))
    (hearly : ∀ k∈s, ((a k).u+(a k).s)%2=0)
    (hrows : BridgeScaledRows A B V ε s w a) : jets A B s w a :=
  jets_of_bridgeRows A B V ε s w a hshape hearly (bridgeRows_of_scaled A B V ε s w a hrows)

#print axioms bridgeRows_of_scaled
#print axioms taylorPositive_of_bridgeRows
#print axioms jets_of_bridgeRows
#print axioms jets_of_scaledRows
end Conjectures.Erdos.P931.FourThree
