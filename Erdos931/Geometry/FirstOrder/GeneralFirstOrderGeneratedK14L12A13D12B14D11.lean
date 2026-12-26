module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK14L12A13D12B14D11Witness

@[expose] public section

/-! Mechanically generated actual system 14+12: 13/12 to 14/11, 42 rows, 49 lower columns, deficit 0, 168 full raw Taylor rows.
Actual noMap theorem: the verified witness is passed to projectiveExclusion_of_witness for the designated slope cell; this is the real arbitrary-characteristic-zero-field exclusion, not a data assertion. -/
namespace Conjectures.Erdos.P931.GeneralFirstOrder.K14L12A13D12B14D11
open ProjectiveTransport Finset
noncomputable section


variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem noMap (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (α h β j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f=pPoles g)
    (hbudget : (pPoles f).card+
      (symmetricDifference (pMarks f (apLabels α h 14)) (pMarks g (apLabels β j 12))).card≤2)
    (hproper : ∀ P ∈ pPoles f, polePart P g*pDegree f=pDegree g*polePart P f)
    (hz : InSlopeCell (13 / 12) (14 / 11) ((pDegree g:ℚ)/(pDegree f:ℚ))) : False :=
  projectiveExclusion_of_witness 14 12 2 1 (13 / 12) (14 / 11) cols top weightCert witness
    f g hf hg α h β j hh hj hp hbudget hproper hz

#print axioms noMap

end
end Conjectures.Erdos.P931.GeneralFirstOrder.K14L12A13D12B14D11
