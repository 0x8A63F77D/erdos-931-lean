module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT0B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B0S12 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B0S24 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B0S36 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B0J24 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 12 12 firstEndpointT0B0S0 firstEndpointT0B0S12
theorem firstEndpointT0B0J36 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 24 12 firstEndpointT0B0J24 firstEndpointT0B0S24
theorem firstEndpointT0B0J41 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 36 5 firstEndpointT0B0J36 firstEndpointT0B0S36
theorem firstEndpointT0B0 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 0 41 (by decide +kernel) firstEndpointT0B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B0
theorem firstEndpointT0B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B1S12 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 1 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B1J23 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 11 firstEndpointT0B1S0 firstEndpointT0B1S12
theorem firstEndpointT0B1 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 1 23 (by decide +kernel) firstEndpointT0B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B1
theorem firstEndpointT0B2S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 2 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B2 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 2 11 (by decide +kernel) firstEndpointT0B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B2
theorem firstEndpointT0B3S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B3 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 3 4 (by decide +kernel) firstEndpointT0B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B3
theorem firstEndpointT0B4S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 4 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT0B4 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ 0 4 1 (by decide +kernel) firstEndpointT0B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0B4

end Conjectures.Erdos.P931.JetThirdCore
