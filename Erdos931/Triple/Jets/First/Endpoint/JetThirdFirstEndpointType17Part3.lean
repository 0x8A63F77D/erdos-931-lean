module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT17B10S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B10S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B10S24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B10J24 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 firstEndpointT17B10S0 firstEndpointT17B10S12
theorem firstEndpointT17B10J31 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 firstEndpointT17B10J24 firstEndpointT17B10S24
theorem firstEndpointT17B10 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) firstEndpointT17B10J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B10
theorem firstEndpointT17B11S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B11S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B11J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 firstEndpointT17B11S0 firstEndpointT17B11S12
theorem firstEndpointT17B11 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) firstEndpointT17B11J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B11
theorem firstEndpointT17B12S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B12 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) firstEndpointT17B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B12
theorem firstEndpointT17B13S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B13 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) firstEndpointT17B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B13
theorem firstEndpointT17B14S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B14S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B14J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 firstEndpointT17B14S0 firstEndpointT17B14S12
theorem firstEndpointT17B14 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) firstEndpointT17B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B14

end Conjectures.Erdos.P931.JetThirdCore
