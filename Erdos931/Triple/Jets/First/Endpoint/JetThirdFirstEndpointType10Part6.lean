module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B13S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B13S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B13S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 24 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B13J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 12 firstEndpointT10B13S0 firstEndpointT10B13S12
theorem firstEndpointT10B13J31 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 7 firstEndpointT10B13J24 firstEndpointT10B13S24
theorem firstEndpointT10B13 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 31 (by decide +kernel) firstEndpointT10B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B13
theorem firstEndpointT10B14S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B14S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B14J16 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 4 firstEndpointT10B14S0 firstEndpointT10B14S12
theorem firstEndpointT10B14 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 16 (by decide +kernel) firstEndpointT10B14J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B14
theorem firstEndpointT10B15S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B15 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 7 (by decide +kernel) firstEndpointT10B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B15
theorem firstEndpointT10B16S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B16 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 2 (by decide +kernel) firstEndpointT10B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B16

end Conjectures.Erdos.P931.JetThirdCore
