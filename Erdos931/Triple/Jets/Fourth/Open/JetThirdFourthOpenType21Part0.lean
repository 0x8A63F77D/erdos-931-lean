module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT21B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B0S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B0S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B0J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 fourthOpenT21B0S0 fourthOpenT21B0S12
theorem fourthOpenT21B0J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 fourthOpenT21B0J24 fourthOpenT21B0S24
theorem fourthOpenT21B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) fourthOpenT21B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B0
theorem fourthOpenT21B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B1S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B1J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 fourthOpenT21B1S0 fourthOpenT21B1S12
theorem fourthOpenT21B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) fourthOpenT21B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B1
theorem fourthOpenT21B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B2S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B2J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 fourthOpenT21B2S0 fourthOpenT21B2S12
theorem fourthOpenT21B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) fourthOpenT21B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B2
theorem fourthOpenT21B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B3 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) fourthOpenT21B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B3

end Conjectures.Erdos.P931.JetThirdCore
