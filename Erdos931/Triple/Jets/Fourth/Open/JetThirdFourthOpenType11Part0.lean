module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT11B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B0S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B0S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B0J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 fourthOpenT11B0S0 fourthOpenT11B0S12
theorem fourthOpenT11B0J31 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 fourthOpenT11B0J24 fourthOpenT11B0S24
theorem fourthOpenT11B0 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) fourthOpenT11B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B0
theorem fourthOpenT11B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B1 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) fourthOpenT11B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B1
theorem fourthOpenT11B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B2S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B2J23 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 fourthOpenT11B2S0 fourthOpenT11B2S12
theorem fourthOpenT11B2 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) fourthOpenT11B2J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B2
theorem fourthOpenT11B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B3 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) fourthOpenT11B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B3
theorem fourthOpenT11B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B4S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B4J16 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 fourthOpenT11B4S0 fourthOpenT11B4S12
theorem fourthOpenT11B4 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) fourthOpenT11B4J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B4
theorem fourthOpenT11B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B5 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) fourthOpenT11B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B5

end Conjectures.Erdos.P931.JetThirdCore
