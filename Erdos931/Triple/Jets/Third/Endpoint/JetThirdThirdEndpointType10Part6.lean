module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B13S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B13S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B13S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B13J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 12 thirdEndpointT10B13S0 thirdEndpointT10B13S12
theorem thirdEndpointT10B13J31 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 7 thirdEndpointT10B13J24 thirdEndpointT10B13S24
theorem thirdEndpointT10B13 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 31 (by decide +kernel) thirdEndpointT10B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B13
theorem thirdEndpointT10B14S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B14S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B14J16 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 4 thirdEndpointT10B14S0 thirdEndpointT10B14S12
theorem thirdEndpointT10B14 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 16 (by decide +kernel) thirdEndpointT10B14J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B14
theorem thirdEndpointT10B15S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B15 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 7 (by decide +kernel) thirdEndpointT10B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B15
theorem thirdEndpointT10B16S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B16 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 2 (by decide +kernel) thirdEndpointT10B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B16

end Conjectures.Erdos.P931.JetThirdCore
