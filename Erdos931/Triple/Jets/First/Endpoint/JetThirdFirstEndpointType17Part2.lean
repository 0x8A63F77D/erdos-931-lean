module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT17B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B5S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B5S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B5S36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B5J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 firstEndpointT17B5S0 firstEndpointT17B5S12
theorem firstEndpointT17B5J36 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 firstEndpointT17B5J24 firstEndpointT17B5S24
theorem firstEndpointT17B5J41 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 firstEndpointT17B5J36 firstEndpointT17B5S36
theorem firstEndpointT17B5 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) firstEndpointT17B5J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B5
theorem firstEndpointT17B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B6S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B6J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 firstEndpointT17B6S0 firstEndpointT17B6S12
theorem firstEndpointT17B6 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) firstEndpointT17B6J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B6
theorem firstEndpointT17B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B7 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) firstEndpointT17B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B7
theorem firstEndpointT17B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B8 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) firstEndpointT17B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B8
theorem firstEndpointT17B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B9 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) firstEndpointT17B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B9

end Conjectures.Erdos.P931.JetThirdCore
