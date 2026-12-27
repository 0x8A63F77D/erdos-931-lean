module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B7S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B7S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B7S36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B7J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 firstEndpointT10B7S0 firstEndpointT10B7S12
theorem firstEndpointT10B7J36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 firstEndpointT10B7J24 firstEndpointT10B7S24
theorem firstEndpointT10B7J41 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 firstEndpointT10B7J36 firstEndpointT10B7S36
theorem firstEndpointT10B7 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) firstEndpointT10B7J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B7
theorem firstEndpointT10B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B8S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B8J23 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 firstEndpointT10B8S0 firstEndpointT10B8S12
theorem firstEndpointT10B8 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) firstEndpointT10B8J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B8
theorem firstEndpointT10B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B9 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) firstEndpointT10B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B9
theorem firstEndpointT10B10S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B10 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) firstEndpointT10B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B10
theorem firstEndpointT10B11S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B11 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) firstEndpointT10B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B11

end Conjectures.Erdos.P931.JetThirdCore
