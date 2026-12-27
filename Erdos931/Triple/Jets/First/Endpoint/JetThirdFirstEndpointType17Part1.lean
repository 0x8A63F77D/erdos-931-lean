module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT17B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B1S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B1S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B1J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 firstEndpointT17B1S0 firstEndpointT17B1S12
theorem firstEndpointT17B1J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 firstEndpointT17B1J24 firstEndpointT17B1S24
theorem firstEndpointT17B1 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) firstEndpointT17B1J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B1
theorem firstEndpointT17B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B2S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B2J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 firstEndpointT17B2S0 firstEndpointT17B2S12
theorem firstEndpointT17B2 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) firstEndpointT17B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B2
theorem firstEndpointT17B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B3 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) firstEndpointT17B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B3
theorem firstEndpointT17B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B4 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) firstEndpointT17B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B4

end Conjectures.Erdos.P931.JetThirdCore
