module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B27S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B27 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) secondOpenT10B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B27
theorem secondOpenT10B28S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B28 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) secondOpenT10B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B28
theorem secondOpenT10B29S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B29 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) secondOpenT10B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B29
theorem secondOpenT10B30S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B30S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B30J16 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 secondOpenT10B30S0 secondOpenT10B30S12
theorem secondOpenT10B30 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) secondOpenT10B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B30
theorem secondOpenT10B31S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B31 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) secondOpenT10B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B31
theorem secondOpenT10B32S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B32 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) secondOpenT10B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B32
theorem secondOpenT10B33S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B33 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) secondOpenT10B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B33
theorem secondOpenT10B34S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B34 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) secondOpenT10B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B34
theorem secondOpenT10B35S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B35 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) secondOpenT10B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B35
theorem secondOpenT10B36S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B36 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) secondOpenT10B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B36
theorem secondOpenT10B37S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B37 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) secondOpenT10B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B37
theorem secondOpenT10B38S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B38 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) secondOpenT10B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B38
theorem secondOpenT10B39S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B39 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) secondOpenT10B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B39
theorem secondOpenT10B40S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B40 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) secondOpenT10B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B40
theorem secondOpenT10B41S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B41 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) secondOpenT10B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B41

end Conjectures.Erdos.P931.JetThirdCore
