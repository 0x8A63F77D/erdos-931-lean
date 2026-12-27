module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT6B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT6B0S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT6B0J16 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 firstEndpointT6B0S0 firstEndpointT6B0S12
theorem firstEndpointT6B0 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) firstEndpointT6B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT6B0
theorem firstEndpointT6B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT6B1 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) firstEndpointT6B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT6B1
theorem firstEndpointT6B2S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT6B2 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) firstEndpointT6B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT6B2
theorem firstEndpointT6B3S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT6B3 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) firstEndpointT6B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT6B3
theorem firstEndpointT6B4S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT6B4 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) firstEndpointT6B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT6B4

end Conjectures.Erdos.P931.JetThirdCore
