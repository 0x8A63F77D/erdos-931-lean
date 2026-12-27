module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B23S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B23S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B23J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 11 thirdEndpointT16B23S0 thirdEndpointT16B23S12
theorem thirdEndpointT16B23 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 23 (by decide +kernel) thirdEndpointT16B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B23
theorem thirdEndpointT16B24S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B24S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B24J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 4 thirdEndpointT16B24S0 thirdEndpointT16B24S12
theorem thirdEndpointT16B24 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 16 (by decide +kernel) thirdEndpointT16B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B24
theorem thirdEndpointT16B25S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B25 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 11 (by decide +kernel) thirdEndpointT16B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B25
theorem thirdEndpointT16B26S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B26 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 7 (by decide +kernel) thirdEndpointT16B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B26
theorem thirdEndpointT16B27S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B27 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 4 (by decide +kernel) thirdEndpointT16B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B27
theorem thirdEndpointT16B28S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B28 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 2 (by decide +kernel) thirdEndpointT16B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B28
theorem thirdEndpointT16B29S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B29 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 1 (by decide +kernel) thirdEndpointT16B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B29

end Conjectures.Erdos.P931.JetThirdCore
