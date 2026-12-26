module
public import Conjectures.Erdos.P931.FourThreeJetsGlue

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

/-- Common early reflection sign for arbitrary prescribed parity δ.
This is essential for system 2, where E=31 is odd. -/
theorem bridgeXZReflectParity (i z h : K) (r c f u s t : ℕ)
    (δ : ℕ) (hpar : (u+s)%2=δ%2) :
    bridgeXZEntry (-i) (-z) (-h) r c f u s t =
      (-1:K)^(δ+r+c)*bridgeXZEntry i z h r c f u s t := by
  by_cases hv : bridgeXZValid r c f u s t
  · obtain ⟨hr,hf,hc,hl⟩ := hv
    have hv' : bridgeXZValid r c f u s t := ⟨hr,hf,hc,hl⟩
    let A := u-r
    let B := s+t-c-f
    let C' := t-f
    have he : (A+B+C')%2=(δ+r+c)%2 := by
      dsimp [A,B,C']
      omega
    have hs : (-1:K)^(A+B+C') = (-1:K)^(δ+r+c) := by
      rw [bridgeNegOnePow_mod (K:=K) (A+B+C'), bridgeNegOnePow_mod (K:=K) (δ+r+c), he]
    simp only [bridgeXZEntry, ite_eq_left hv']
    rw [show -i=(-1:K)*i by ring, show -z=(-1:K)*z by ring,
      show -h=(-1:K)*h by ring, mul_pow, mul_pow, mul_pow]
    change (u.choose r:K)*((-1:K)^A*i^A)*(t.choose f:K)*
        (s.choose (c+f-t):K)*((-1:K)^B*z^B)*((-1:K)^C'*h^C') =
      (-1:K)^(δ+r+c)*((u.choose r:K)*i^A*(t.choose f:K)*
        (s.choose (c+f-t):K)*z^B*h^C')
    rw [← hs, pow_add, pow_add]
    ring
  · simp [bridgeXZEntry,hv]


theorem taylorEarlyReflectParity (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (i j z h : K) (l : Index) (δ : ℕ)
    (he : ∀ k ∈ s, ((a k).u+(a k).s)%2=δ%2) :
    taylor s w a (-i) j (-z) (-h) l = (-1:K)^(δ+l.r+l.c) * taylor s w a i j z h l := by
  rw [taylor_eq_rawEntries, taylor_eq_rawEntries, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [rawTaylorEntry_factor, rawTaylorEntry_factor,
    bridgeXZReflectParity i z h l.r l.c l.f (a k).u (a k).s (a k).t δ (he k hk)]
  ring


theorem taylorActualEarlyReflectParity (s : Finset ι) (w : ι→K) (a : ι→Col n)
    (i j : K) (x y : ℕ) (l : Index) (δ : ℕ)
    (he : ∀ k∈s, ((a k).u+(a k).s)%2=δ%2) :
    taylor s w a (-i) j (bridgeActualCentre (-i) j x y)
      (bridgeActualSlope (-i) x) l =
      (-1:K)^(δ+l.r+l.c) * taylor s w a i j (bridgeActualCentre i j x y)
        (bridgeActualSlope i x) l := by
  have hη : 4*(-i)^3-20*(-i) = -(4*i^3-20*i) := by ring
  have hz : bridgeActualCentre (-i) j x y = -bridgeActualCentre i j x y := by
    unfold bridgeActualCentre
    rw [hη, mul_neg, neg_div]
  have hs : bridgeActualSlope (-i) x = -bridgeActualSlope i x := by
    unfold bridgeActualSlope
    rw [hη, neg_div]
  rw [hz,hs]
  exact taylorEarlyReflectParity s w a i j (bridgeActualCentre i j x y)
    (bridgeActualSlope i x) l δ he


variable [CharZero K] [DecidableEq K]

theorem jets_of_bridgeRows_parity (A B V ε δ : ℕ) (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (hshape : ∀ k∈s, (a k).v/2≤V ∧ (a k).v=ε+2*((a k).v/2))
    (hearly : ∀ k∈s, ((a k).u+(a k).s)%2=δ%2)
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
    rw [taylorActualEarlyReflectParity s w a (ip:K) J x y l δ hearly,hp,mul_zero]
  have hnIJ : taylor s w a (-(ip:K)) (-J) (bridgeActualCentre (-(ip:K)) (-J) x y)
      (bridgeActualSlope (-(ip:K)) x) l=0 := by
    rw [taylorActualEarlyReflectParity s w a (ip:K) (-J) x y l δ hearly,hnJ,mul_zero]
  rcases hiSign with hi | hi <;> rcases hjSign with hj | hj
  · rw [hi,hj]; exact hp
  · rw [hi,hj]; exact hnJ
  · rw [hi,hj]; exact hnI
  · rw [hi,hj]; exact hnIJ

theorem jets_of_scaledRows_parity (A B V ε δ : ℕ) (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (hshape : ∀ k∈s, (a k).v/2≤V ∧ (a k).v=ε+2*((a k).v/2))
    (hearly : ∀ k∈s, ((a k).u+(a k).s)%2=δ%2)
    (hrows : BridgeScaledRows A B V ε s w a) : jets A B s w a :=
  jets_of_bridgeRows_parity A B V ε δ s w a hshape hearly (bridgeRows_of_scaled A B V ε s w a hrows)


#print axioms bridgeXZReflectParity
#print axioms taylorEarlyReflectParity
#print axioms taylorActualEarlyReflectParity
#print axioms jets_of_bridgeRows_parity
#print axioms jets_of_scaledRows_parity

end Conjectures.Erdos.P931.FourThree
