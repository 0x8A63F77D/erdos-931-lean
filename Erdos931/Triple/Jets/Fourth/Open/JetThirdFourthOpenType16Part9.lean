module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B30S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B30S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B30S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B30J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 fourthOpenT16B30S0 fourthOpenT16B30S12
theorem fourthOpenT16B30J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 fourthOpenT16B30J24 fourthOpenT16B30S24
theorem fourthOpenT16B30 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) fourthOpenT16B30J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B30
theorem fourthOpenT16B31S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B31S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B31J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 fourthOpenT16B31S0 fourthOpenT16B31S12
theorem fourthOpenT16B31 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) fourthOpenT16B31J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B31
theorem fourthOpenT16B32S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B32S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B32J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 fourthOpenT16B32S0 fourthOpenT16B32S12
theorem fourthOpenT16B32 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) fourthOpenT16B32J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B32
theorem fourthOpenT16B33S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B33 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) fourthOpenT16B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B33

end Conjectures.Erdos.P931.JetThirdCore
