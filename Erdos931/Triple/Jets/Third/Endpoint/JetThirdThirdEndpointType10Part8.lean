module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B22S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B22S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B22S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B22J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 thirdEndpointT10B22S0 thirdEndpointT10B22S12
theorem thirdEndpointT10B22J31 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 thirdEndpointT10B22J24 thirdEndpointT10B22S24
theorem thirdEndpointT10B22 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) thirdEndpointT10B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B22
theorem thirdEndpointT10B23S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B23S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B23J16 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 thirdEndpointT10B23S0 thirdEndpointT10B23S12
theorem thirdEndpointT10B23 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) thirdEndpointT10B23J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B23
theorem thirdEndpointT10B24S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B24 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) thirdEndpointT10B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B24
theorem thirdEndpointT10B25S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B25 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) thirdEndpointT10B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B25
theorem thirdEndpointT10B26S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B26S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B26J23 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 thirdEndpointT10B26S0 thirdEndpointT10B26S12
theorem thirdEndpointT10B26 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) thirdEndpointT10B26J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B26

end Conjectures.Erdos.P931.JetThirdCore
