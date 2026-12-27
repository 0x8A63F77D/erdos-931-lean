module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B17S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B17S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B17S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B17S36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B17J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 fourthOpenT10B17S0 fourthOpenT10B17S12
theorem fourthOpenT10B17J36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 fourthOpenT10B17J24 fourthOpenT10B17S24
theorem fourthOpenT10B17J41 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 fourthOpenT10B17J36 fourthOpenT10B17S36
theorem fourthOpenT10B17 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) fourthOpenT10B17J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B17
theorem fourthOpenT10B18S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B18S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B18J23 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 fourthOpenT10B18S0 fourthOpenT10B18S12
theorem fourthOpenT10B18 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) fourthOpenT10B18J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B18
theorem fourthOpenT10B19S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B19 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) fourthOpenT10B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B19
theorem fourthOpenT10B20S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B20 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) fourthOpenT10B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B20
theorem fourthOpenT10B21S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B21 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) fourthOpenT10B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B21

end Conjectures.Erdos.P931.JetThirdCore
