module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B23S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B23S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B23J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 11 fourthOpenT16B23S0 fourthOpenT16B23S12
theorem fourthOpenT16B23 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 23 (by decide +kernel) fourthOpenT16B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B23
theorem fourthOpenT16B24S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B24S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B24J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 4 fourthOpenT16B24S0 fourthOpenT16B24S12
theorem fourthOpenT16B24 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 16 (by decide +kernel) fourthOpenT16B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B24
theorem fourthOpenT16B25S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 4 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B25 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 4 11 (by decide +kernel) fourthOpenT16B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B25
theorem fourthOpenT16B26S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 5 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B26 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 5 7 (by decide +kernel) fourthOpenT16B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B26
theorem fourthOpenT16B27S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 6 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B27 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 6 4 (by decide +kernel) fourthOpenT16B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B27
theorem fourthOpenT16B28S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 7 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B28 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 7 2 (by decide +kernel) fourthOpenT16B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B28
theorem fourthOpenT16B29S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 8 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B29 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 8 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 8 1 (by decide +kernel) fourthOpenT16B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B29

end Conjectures.Erdos.P931.JetThirdCore
