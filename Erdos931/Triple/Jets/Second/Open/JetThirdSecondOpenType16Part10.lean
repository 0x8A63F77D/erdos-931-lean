module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B34S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B34 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) secondOpenT16B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B34
theorem secondOpenT16B35S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B35 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) secondOpenT16B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B35
theorem secondOpenT16B36S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B36 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) secondOpenT16B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B36
theorem secondOpenT16B37S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B37 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) secondOpenT16B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B37
theorem secondOpenT16B38S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B38S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B38J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 secondOpenT16B38S0 secondOpenT16B38S12
theorem secondOpenT16B38 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) secondOpenT16B38J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B38
theorem secondOpenT16B39S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B39S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B39J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 secondOpenT16B39S0 secondOpenT16B39S12
theorem secondOpenT16B39 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) secondOpenT16B39J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B39
theorem secondOpenT16B40S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B40 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) secondOpenT16B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B40
theorem secondOpenT16B41S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B41 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) secondOpenT16B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B41
theorem secondOpenT16B42S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B42 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) secondOpenT16B42S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B42
theorem secondOpenT16B43S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B43 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) secondOpenT16B43S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B43
theorem secondOpenT16B44S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B44 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) secondOpenT16B44S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B44

end Conjectures.Erdos.P931.JetThirdCore
