module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B23S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B23S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B23J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 11 firstEndpointT16B23S0 firstEndpointT16B23S12
theorem firstEndpointT16B23 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 23 (by decide +kernel) firstEndpointT16B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B23
theorem firstEndpointT16B24S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B24S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B24J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 4 firstEndpointT16B24S0 firstEndpointT16B24S12
theorem firstEndpointT16B24 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 16 (by decide +kernel) firstEndpointT16B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B24
theorem firstEndpointT16B25S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B25 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 11 (by decide +kernel) firstEndpointT16B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B25
theorem firstEndpointT16B26S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B26 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 7 (by decide +kernel) firstEndpointT16B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B26
theorem firstEndpointT16B27S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B27 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 4 (by decide +kernel) firstEndpointT16B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B27
theorem firstEndpointT16B28S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B28 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 2 (by decide +kernel) firstEndpointT16B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B28
theorem firstEndpointT16B29S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B29 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 1 (by decide +kernel) firstEndpointT16B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B29

end Conjectures.Erdos.P931.JetThirdCore
