module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B2S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B2S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B2J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 thirdEndpointT10B2S0 thirdEndpointT10B2S12
theorem thirdEndpointT10B2J31 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 thirdEndpointT10B2J24 thirdEndpointT10B2S24
theorem thirdEndpointT10B2 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) thirdEndpointT10B2J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B2
theorem thirdEndpointT10B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B3S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B3J16 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 thirdEndpointT10B3S0 thirdEndpointT10B3S12
theorem thirdEndpointT10B3 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) thirdEndpointT10B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B3
theorem thirdEndpointT10B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B4 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) thirdEndpointT10B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B4
theorem thirdEndpointT10B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B5 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) thirdEndpointT10B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B5

end Conjectures.Erdos.P931.JetThirdCore
