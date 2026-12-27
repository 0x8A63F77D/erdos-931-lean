module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B14S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B14S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B14J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 11 thirdEndpointT16B14S0 thirdEndpointT16B14S12
theorem thirdEndpointT16B14 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 23 (by decide +kernel) thirdEndpointT16B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B14
theorem thirdEndpointT16B15S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B15S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B15J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 4 thirdEndpointT16B15S0 thirdEndpointT16B15S12
theorem thirdEndpointT16B15 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 16 (by decide +kernel) thirdEndpointT16B15J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B15
theorem thirdEndpointT16B16S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B16 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 5 11 (by decide +kernel) thirdEndpointT16B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B16
theorem thirdEndpointT16B17S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B17 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 6 7 (by decide +kernel) thirdEndpointT16B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B17
theorem thirdEndpointT16B18S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B18 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 7 4 (by decide +kernel) thirdEndpointT16B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B18
theorem thirdEndpointT16B19S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B19 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 8 2 (by decide +kernel) thirdEndpointT16B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B19
theorem thirdEndpointT16B20S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B20 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 9 1 (by decide +kernel) thirdEndpointT16B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B20

end Conjectures.Erdos.P931.JetThirdCore
