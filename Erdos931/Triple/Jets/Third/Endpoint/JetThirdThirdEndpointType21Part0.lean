module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT21B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B0S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B0J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 thirdEndpointT21B0S0 thirdEndpointT21B0S12
theorem thirdEndpointT21B0J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 thirdEndpointT21B0J24 thirdEndpointT21B0S24
theorem thirdEndpointT21B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) thirdEndpointT21B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B0
theorem thirdEndpointT21B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B1S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B1J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 thirdEndpointT21B1S0 thirdEndpointT21B1S12
theorem thirdEndpointT21B1 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) thirdEndpointT21B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B1
theorem thirdEndpointT21B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B2S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B2J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 thirdEndpointT21B2S0 thirdEndpointT21B2S12
theorem thirdEndpointT21B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) thirdEndpointT21B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B2
theorem thirdEndpointT21B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B3 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) thirdEndpointT21B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B3

end Conjectures.Erdos.P931.JetThirdCore
