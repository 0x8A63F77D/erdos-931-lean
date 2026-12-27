module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B17S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B17S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B17S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B17S36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B17J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 thirdEndpointT10B17S0 thirdEndpointT10B17S12
theorem thirdEndpointT10B17J36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 thirdEndpointT10B17J24 thirdEndpointT10B17S24
theorem thirdEndpointT10B17J41 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 thirdEndpointT10B17J36 thirdEndpointT10B17S36
theorem thirdEndpointT10B17 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) thirdEndpointT10B17J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B17
theorem thirdEndpointT10B18S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B18S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B18J23 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 thirdEndpointT10B18S0 thirdEndpointT10B18S12
theorem thirdEndpointT10B18 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) thirdEndpointT10B18J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B18
theorem thirdEndpointT10B19S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B19 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) thirdEndpointT10B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B19
theorem thirdEndpointT10B20S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B20 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) thirdEndpointT10B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B20
theorem thirdEndpointT10B21S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B21 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) thirdEndpointT10B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B21

end Conjectures.Erdos.P931.JetThirdCore
