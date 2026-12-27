module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT17B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B1S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B1S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B1J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 fourthOpenT17B1S0 fourthOpenT17B1S12
theorem fourthOpenT17B1J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 fourthOpenT17B1J24 fourthOpenT17B1S24
theorem fourthOpenT17B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) fourthOpenT17B1J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B1
theorem fourthOpenT17B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B2S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B2J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 fourthOpenT17B2S0 fourthOpenT17B2S12
theorem fourthOpenT17B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) fourthOpenT17B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B2
theorem fourthOpenT17B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B3 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) fourthOpenT17B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B3
theorem fourthOpenT17B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B4 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) fourthOpenT17B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B4

end Conjectures.Erdos.P931.JetThirdCore
