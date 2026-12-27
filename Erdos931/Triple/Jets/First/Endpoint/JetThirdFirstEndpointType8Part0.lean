module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT8B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B0S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B0J16 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 firstEndpointT8B0S0 firstEndpointT8B0S12
theorem firstEndpointT8B0 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) firstEndpointT8B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B0
theorem firstEndpointT8B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B1 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) firstEndpointT8B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B1
theorem firstEndpointT8B2S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B2 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) firstEndpointT8B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B2
theorem firstEndpointT8B3S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B3 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) firstEndpointT8B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B3
theorem firstEndpointT8B4S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B4 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) firstEndpointT8B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B4
theorem firstEndpointT8B5S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B5 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) firstEndpointT8B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B5
theorem firstEndpointT8B6S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B6 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) firstEndpointT8B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B6
theorem firstEndpointT8B7S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT8B7 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) firstEndpointT8B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8B7

end Conjectures.Erdos.P931.JetThirdCore
