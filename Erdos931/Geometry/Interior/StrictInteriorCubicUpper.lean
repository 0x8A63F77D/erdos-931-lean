module
public import Erdos931.Geometry.Interior.StrictInteriorCubicFiltration

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual cubic grid kernel dimension bound in the large early-degree
case. The small-prime exclusion must provide hlarge separately. -/
theorem strictCubicSpace_upper (k l : ℕ) (F G : InfinityPoleMap K)
    (hk : 0<k)
    (hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M)
    (hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hlarge : 4*(l-3)<F.M) :
    Module.finrank K (strictCubicSpace (K:=K) k l F.M G.M 0) ≤12*(l-2) := by
  let r := fun j=>strictCubicRank K k l F.M G.M j
  let d := fun j=>Module.finrank K (strictCubicSpace (K:=K) k l F.M G.M j)
  have hr0 : r 0≤3 := by
    by_cases hz : r 0=0
    · omega
    · have ha := strictCubicRank_active (K:=K) k l F.M G.M 0 (by change 0<r 0; omega)
      have hb := strictCubicSpace_rank_deficit k l 0 F G hp hj hinf hfin hgen hlarge ha
      have hc := Finset.card_le_univ (strictTwistedActive (strictAPRootPoly k)
        (strictCubicSpace (K:=K) k l F.M G.M 0))
      rw [Fintype.card_fin] at hc
      change r 0 < _ at hb
      omega
  have hmono : ∀ j t,j≤t → r t≤r j := fun j t h=>strictCubicRank_mono k l F.M G.M j t h
  have hg : ∀ j,0<r (j+3) → r (j+3)+2≤r j := fun j h=>
    strictCubicRank_growth k l j F G hk hlo hhi hp hj hinf hfin hgen hlarge h
  have hr3 : r 3≤1 := by
    by_cases hz : r 3=0
    · omega
    · have hh := hg 0 (by change 0<r 3; omega)
      change r 3+2≤r 0 at hh
      omega
  have hr6 : r 6=0 := by
    by_contra hz
    have hh := hg 3 (by change 0<r 6; omega)
    change r 6+2≤r 3 at hh
    omega
  have hd6 : d 6=0 := strictCubicRank_zero k l F.M G.M 6 hr6
  have hloss : ∀ j,d j≤d (j+1)+(l-2)*r j := fun j=>strictCubicSpace_loss k l F.M G.M j
  have hr1 := (hmono 0 1 (by decide)).trans hr0
  have hr2 := (hmono 0 2 (by decide)).trans hr0
  have hr4 := (hmono 3 4 (by decide)).trans hr3
  have hr5 := (hmono 3 5 (by decide)).trans hr3
  have h0 := (hloss 0).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr0) _)
  have h1 := (hloss 1).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr1) _)
  have h2 := (hloss 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr2) _)
  have h3 := (hloss 3).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr3) _)
  have h4 := (hloss 4).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr4) _)
  have h5 := (hloss 5).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr5) _)
  norm_num only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  change d 0≤12*(l-2)
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictCubicSpace_upper
