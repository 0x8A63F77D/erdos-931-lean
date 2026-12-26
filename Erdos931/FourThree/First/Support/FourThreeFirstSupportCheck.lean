module
public import Erdos931.FourThree.First.Core.FourThreeFirstWitness
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def firstSupportWeight (a : Col 15) (m d : ℤ) : ℤ :=
  ((a.u:ℤ)+3*a.s+6*a.t)*m+((a.v:ℤ)-2*a.s-2*a.t)*d

/-- Actual low support for the first open interval (1,6/5), including the
parities and the bounded Y degree used in the Bernstein basis. -/
def FirstColumnOK (a : Col 15) : Prop :=
  a.v ≤ 13 ∧ a.v % 2 = 1 ∧ (a.u + a.s) % 2 = 0 ∧
  firstSupportWeight a 1 1 ≤ firstSupportWeight firstTop 1 1 ∧
  firstSupportWeight a 5 6 ≤ firstSupportWeight firstTop 5 6 ∧
  (firstSupportWeight a 1 1 < firstSupportWeight firstTop 1 1 ∨ firstSupportWeight a 5 6 < firstSupportWeight firstTop 5 6)

instance (a : Col 15) : Decidable (FirstColumnOK a) := by
  unfold FirstColumnOK
  infer_instance

theorem firstGroup0_support : firstGroup0.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup1_support : firstGroup1.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup2_support : firstGroup2.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup3_support : firstGroup3.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup4_support : firstGroup4.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup5_support : firstGroup5.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup6_support : firstGroup6.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup7_support : firstGroup7.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup8_support : firstGroup8.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup9_support : firstGroup9.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup10_support : firstGroup10.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup11_support : firstGroup11.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup12_support : firstGroup12.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup13_support : firstGroup13.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup14_support : firstGroup14.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup15_support : firstGroup15.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup16_support : firstGroup16.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup17_support : firstGroup17.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup18_support : firstGroup18.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup19_support : firstGroup19.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup20_support : firstGroup20.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup21_support : firstGroup21.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup22_support : firstGroup22.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup23_support : firstGroup23.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup24_support : firstGroup24.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup25_support : firstGroup25.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup26_support : firstGroup26.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup27_support : firstGroup27.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup28_support : firstGroup28.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup29_support : firstGroup29.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup30_support : firstGroup30.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup31_support : firstGroup31.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup32_support : firstGroup32.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup33_support : firstGroup33.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup34_support : firstGroup34.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup35_support : firstGroup35.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup36_support : firstGroup36.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup37_support : firstGroup37.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup38_support : firstGroup38.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup39_support : firstGroup39.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup40_support : firstGroup40.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup41_support : firstGroup41.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup42_support : firstGroup42.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup43_support : firstGroup43.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup44_support : firstGroup44.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup45_support : firstGroup45.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup46_support : firstGroup46.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup47_support : firstGroup47.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup48_support : firstGroup48.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup49_support : firstGroup49.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstGroup50_support : firstGroup50.entries.all (fun a => decide (FirstColumnOK a.1)) = true := by
  decide +kernel

theorem firstColumnSupport : firstLowList.all (fun a => decide (FirstColumnOK a.1)) = true := by
  simp only [firstLowList, firstGroups, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    firstGroup0_support,
    firstGroup1_support,
    firstGroup2_support,
    firstGroup3_support,
    firstGroup4_support,
    firstGroup5_support,
    firstGroup6_support,
    firstGroup7_support,
    firstGroup8_support,
    firstGroup9_support,
    firstGroup10_support,
    firstGroup11_support,
    firstGroup12_support,
    firstGroup13_support,
    firstGroup14_support,
    firstGroup15_support,
    firstGroup16_support,
    firstGroup17_support,
    firstGroup18_support,
    firstGroup19_support,
    firstGroup20_support,
    firstGroup21_support,
    firstGroup22_support,
    firstGroup23_support,
    firstGroup24_support,
    firstGroup25_support,
    firstGroup26_support,
    firstGroup27_support,
    firstGroup28_support,
    firstGroup29_support,
    firstGroup30_support,
    firstGroup31_support,
    firstGroup32_support,
    firstGroup33_support,
    firstGroup34_support,
    firstGroup35_support,
    firstGroup36_support,
    firstGroup37_support,
    firstGroup38_support,
    firstGroup39_support,
    firstGroup40_support,
    firstGroup41_support,
    firstGroup42_support,
    firstGroup43_support,
    firstGroup44_support,
    firstGroup45_support,
    firstGroup46_support,
    firstGroup47_support,
    firstGroup48_support,
    firstGroup49_support,
    firstGroup50_support, Bool.true_and]

theorem firstColumnOK (i : Fin firstLowList.length) : FirstColumnOK (firstLowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp firstColumnSupport (firstLowList.get i)
    (List.mem_iff_get.mpr ⟨i, rfl⟩))

theorem firstTopParity : firstTop.v ≤ 13 ∧ firstTop.v % 2 = 1 ∧
    (firstTop.u+firstTop.s)%2 = 0 ∧ firstTop.t = 0 := by decide

#print axioms firstColumnSupport
#print axioms firstColumnOK
#print axioms firstTopParity

end Conjectures.Erdos.P931.FourThree
