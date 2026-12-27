module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B13S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B13S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B13S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B13S36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B13J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 firstEndpointT4B13S0 firstEndpointT4B13S12
theorem firstEndpointT4B13J36 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 firstEndpointT4B13J24 firstEndpointT4B13S24
theorem firstEndpointT4B13J41 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 firstEndpointT4B13J36 firstEndpointT4B13S36
theorem firstEndpointT4B13 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) firstEndpointT4B13J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B13
theorem firstEndpointT4B14S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B14S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B14S24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B14J24 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 firstEndpointT4B14S0 firstEndpointT4B14S12
theorem firstEndpointT4B14J31 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 firstEndpointT4B14J24 firstEndpointT4B14S24
theorem firstEndpointT4B14 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) firstEndpointT4B14J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B14

end Conjectures.Erdos.P931.JetThirdCore
