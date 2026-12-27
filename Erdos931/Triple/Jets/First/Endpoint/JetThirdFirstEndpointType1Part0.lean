module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT1B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B0S12 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B0J23 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 firstEndpointT1B0S0 firstEndpointT1B0S12
theorem firstEndpointT1B0 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) firstEndpointT1B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1B0
theorem firstEndpointT1B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B1 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) firstEndpointT1B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1B1
theorem firstEndpointT1B2S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B2 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) firstEndpointT1B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1B2
theorem firstEndpointT1B3S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B3 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) firstEndpointT1B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1B3
theorem firstEndpointT1B4S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B4 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) firstEndpointT1B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1B4
theorem firstEndpointT1B5S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT1B5 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) firstEndpointT1B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1B5

end Conjectures.Erdos.P931.JetThirdCore
