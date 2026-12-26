module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderSolution

@[expose] public section

namespace Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO033
open Finset
noncomputable section

def I : Axis := ⟨[⟨-6,46080⟩,⟨-4,-7680⟩,⟨-2,3072⟩,⟨0,-2304⟩,⟨2,3072⟩,⟨4,-7680⟩,⟨6,46080⟩],6,46080⟩
def J : Axis := ⟨[⟨-6,46080⟩,⟨-4,-7680⟩,⟨-2,3072⟩,⟨0,-2304⟩,⟨2,3072⟩,⟨4,-7680⟩,⟨6,46080⟩],6,46080⟩
def base : ℕ := 2^79
def top : Term 3 := ⟨⟨0,4,2,by decide⟩,710010⟩
def terms : List (Term 3) := [
  ⟨⟨0,0,0,by decide⟩,-16362720⟩,
  ⟨⟨2,0,0,by decide⟩,634920⟩,
  ⟨⟨0,2,0,by decide⟩,324225⟩,
  ⟨⟨0,0,1,by decide⟩,33125136⟩,
  ⟨⟨2,0,1,by decide⟩,8943924⟩,
  ⟨⟨0,2,1,by decide⟩,-2326335⟩,
  ⟨⟨0,0,2,by decide⟩,19559664⟩,
  ⟨⟨2,0,2,by decide⟩,-2341405⟩,
  ⟨⟨4,0,2,by decide⟩,188650⟩,
  ⟨⟨0,2,2,by decide⟩,-2321084⟩,
  ⟨⟨2,2,2,by decide⟩,-924385⟩,
  ⟨⟨0,0,3,by decide⟩,-36322080⟩,
  ⟨⟨2,0,3,by decide⟩,307875⟩,
  ⟨⟨4,0,3,by decide⟩,25725⟩,
  ⟨⟨0,2,3,by decide⟩,-3222120⟩
]

theorem leftBound : bounded I = true := by decide +kernel
theorem rightBound : bounded J = true := by decide +kernel
theorem leftCover : covered 7 I = true := by decide +kernel
theorem rightCover : covered 7 J = true := by decide +kernel
theorem weightCert : WeightCertificate 7 7 1 1 (1) (7/6) (cols terms) top.col := by
  decide +kernel
theorem full : (rays 3 1 1).all (check I J base (top :: terms)) = true := by
  decide +kernel

theorem certified : ∃ (N : ℕ) (cs : Fin N → Col 3) (lead : Col 3),
    WeightCertificate 7 7 1 1 (1) (7/6) cs lead ∧
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels 7) (centeredLabels 7) 1 1
      (withTop univ) (plus 1 w) (plus lead cs) :=
  ⟨_, _, _, weightCert,
    witness 7 7 1 1 (by decide) (by decide) I J leftBound rightBound
      leftCover rightCover top terms (by decide +kernel) base full⟩

end
end Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO033

#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO033.certified
