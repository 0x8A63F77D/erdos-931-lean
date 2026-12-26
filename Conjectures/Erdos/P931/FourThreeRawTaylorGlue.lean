module
public import Conjectures.Erdos.P931.FourThreeRawTaylor
public import Conjectures.Erdos.P931.FourThreeReflection

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset
variable {K : Type*} [Field K] {n : ℕ}

/-- The original Taylor entry factors into the original Y Taylor
coefficient and the exact X/shifted-jet coefficient of the row adapter. -/
theorem rawTaylorEntry_factor (i j z h : K) (a : Col n) (l : Index) :
    rawTaylorEntry i j z h a l =
      bridgeLabelBin a.v l.d j * bridgeXZEntry i z h l.r l.c l.f a.u a.s a.t := by
  by_cases hx : bridgeXZValid l.r l.c l.f a.u a.s a.t
  · obtain ⟨hr,hf,hl,hu⟩ := hx
    have hx' : bridgeXZValid l.r l.c l.f a.u a.s a.t := ⟨hr,hf,hl,hu⟩
    by_cases hd : l.d ≤ a.v
    · have hc : l.r≤a.u ∧ l.d≤a.v ∧ l.f≤a.t ∧ a.t-l.f≤l.c ∧ l.c≤a.s+a.t-l.f :=
        ⟨hr,hd,hf,hl,hu⟩
      have he : l.c-(a.t-l.f)=l.c+l.f-a.t := by omega
      have he' : a.s-(l.c-(a.t-l.f))=a.s+a.t-l.c-l.f := by omega
      simp only [rawTaylorEntry, ite_eq_left hc, bridgeLabelBin, bridgeXZEntry, ite_eq_left hx', bin]
      rw [he',he]
      ring
    · have hc : ¬(l.r≤a.u ∧ l.d≤a.v ∧ l.f≤a.t ∧ a.t-l.f≤l.c ∧ l.c≤a.s+a.t-l.f) :=
        fun h => hd h.2.1
      have hv0 : a.v.choose l.d=0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [rawTaylorEntry, ite_eq_right hc]
      simp [bridgeLabelBin,hv0]
  · have hc : ¬(l.r≤a.u ∧ l.d≤a.v ∧ l.f≤a.t ∧ a.t-l.f≤l.c ∧ l.c≤a.s+a.t-l.f) :=
      fun h => hx ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
    rw [rawTaylorEntry, ite_eq_right hc, bridgeXZEntry, ite_eq_right hx]
    simp

variable {ι : Type*}

theorem taylorEarlyReflect (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (i j z h : K) (l : Index)
    (he : ∀ k ∈ s, ((a k).u+(a k).s)%2=0) :
    taylor s w a (-i) j (-z) (-h) l = (-1:K)^(l.r+l.c) * taylor s w a i j z h l := by
  rw [taylor_eq_rawEntries, taylor_eq_rawEntries, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [rawTaylorEntry_factor, rawTaylorEntry_factor,
    bridgeXZReflect i z h l.r l.c l.f (a k).u (a k).s (a k).t (he k hk)]
  ring

theorem taylorLateReflect (s : Finset ι) (w : ι → K) (a : ι → Col n)
    (i j z h : K) (l : Index) (ε : ℕ)
    (he : ∀ k ∈ s, (a k).v%2=ε%2) :
    taylor s w a i (-j) z h l = (-1:K)^(ε+l.d) * taylor s w a i j z h l := by
  rw [taylor_eq_rawEntries, taylor_eq_rawEntries, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [rawTaylorEntry_factor, rawTaylorEntry_factor,
    bridgeLabelReflect j (a k).v l.d ε (he k hk)]
  ring

def bridgeActualCentre (i j : K) (x y : ℕ) : K :=
  (y:K)*(4*i^3-20*i)/((x:K)*(3*j^2-4))

def bridgeActualSlope (i : K) (x : ℕ) : K := (4*i^3-20*i)/(x:K)

theorem taylorActualEarlyReflect (s : Finset ι) (w : ι→K) (a : ι→Col n)
    (i j : K) (x y : ℕ) (l : Index)
    (he : ∀ k∈s, ((a k).u+(a k).s)%2=0) :
    taylor s w a (-i) j (bridgeActualCentre (-i) j x y)
      (bridgeActualSlope (-i) x) l =
      (-1:K)^(l.r+l.c) * taylor s w a i j (bridgeActualCentre i j x y)
        (bridgeActualSlope i x) l := by
  have hη : 4*(-i)^3-20*(-i) = -(4*i^3-20*i) := by ring
  have hz : bridgeActualCentre (-i) j x y = -bridgeActualCentre i j x y := by
    unfold bridgeActualCentre
    rw [hη, mul_neg, neg_div]
  have hs : bridgeActualSlope (-i) x = -bridgeActualSlope i x := by
    unfold bridgeActualSlope
    rw [hη, neg_div]
  rw [hz,hs]
  exact taylorEarlyReflect s w a i j (bridgeActualCentre i j x y)
    (bridgeActualSlope i x) l he

theorem taylorActualLateReflect (s : Finset ι) (w : ι→K) (a : ι→Col n)
    (i j : K) (x y : ℕ) (l : Index) (ε : ℕ)
    (he : ∀ k∈s, (a k).v%2=ε%2) :
    taylor s w a i (-j) (bridgeActualCentre i (-j) x y)
      (bridgeActualSlope i x) l =
      (-1:K)^(ε+l.d) * taylor s w a i j (bridgeActualCentre i j x y)
        (bridgeActualSlope i x) l := by
  have hμ : (-j)^2=j^2 := by ring
  have hz : bridgeActualCentre i (-j) x y = bridgeActualCentre i j x y := by
    unfold bridgeActualCentre
    rw [hμ]
  rw [hz]
  exact taylorLateReflect s w a i j (bridgeActualCentre i j x y)
    (bridgeActualSlope i x) l ε he

#print axioms rawTaylorEntry_factor
#print axioms taylorEarlyReflect
#print axioms taylorLateReflect
#print axioms taylorActualEarlyReflect
#print axioms taylorActualLateReflect
end Conjectures.Erdos.P931.FourThree
