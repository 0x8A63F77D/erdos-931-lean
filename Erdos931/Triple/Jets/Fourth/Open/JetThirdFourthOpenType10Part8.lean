module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B22S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B22S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B22S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B22J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 fourthOpenT10B22S0 fourthOpenT10B22S12
theorem fourthOpenT10B22J31 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 fourthOpenT10B22J24 fourthOpenT10B22S24
theorem fourthOpenT10B22 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) fourthOpenT10B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B22
theorem fourthOpenT10B23S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B23S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B23J16 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 fourthOpenT10B23S0 fourthOpenT10B23S12
theorem fourthOpenT10B23 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) fourthOpenT10B23J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B23
theorem fourthOpenT10B24S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B24 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) fourthOpenT10B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B24
theorem fourthOpenT10B25S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B25 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) fourthOpenT10B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B25
theorem fourthOpenT10B26S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B26S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B26J23 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 fourthOpenT10B26S0 fourthOpenT10B26S12
theorem fourthOpenT10B26 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) fourthOpenT10B26J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B26

end Conjectures.Erdos.P931.JetThirdCore
