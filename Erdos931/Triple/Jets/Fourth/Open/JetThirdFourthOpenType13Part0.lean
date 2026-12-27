module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT13B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B0S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B0J23 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 fourthOpenT13B0S0 fourthOpenT13B0S12
theorem fourthOpenT13B0 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) fourthOpenT13B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B0
theorem fourthOpenT13B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B1 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) fourthOpenT13B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B1
theorem fourthOpenT13B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B2 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) fourthOpenT13B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B2
theorem fourthOpenT13B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B3 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) fourthOpenT13B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B3
theorem fourthOpenT13B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B4 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) fourthOpenT13B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B4
theorem fourthOpenT13B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B5 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) fourthOpenT13B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B5
theorem fourthOpenT13B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B6 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) fourthOpenT13B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B6
theorem fourthOpenT13B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B7 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) fourthOpenT13B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B7
theorem fourthOpenT13B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B8 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) fourthOpenT13B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B8
theorem fourthOpenT13B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT13B9 : blockCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) fourthOpenT13B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13B9

end Conjectures.Erdos.P931.JetThirdCore
