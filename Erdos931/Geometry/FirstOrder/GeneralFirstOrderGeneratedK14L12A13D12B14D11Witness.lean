module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK14L12A13D12B14D11LocalChecks

@[expose] public section

/-! Mechanically generated actual system 14+12: 13/12 to 14/11, 42 rows, 49 lower columns, deficit 0, 168 full raw Taylor rows.
Global structural merge: the verified cover, exact reduction, packed inverse data, chosen-column injectivity, pole weights and full needs count are combined by witness_of_batchData into the actual TaylorOK witness. -/
namespace Conjectures.Erdos.P931.GeneralFirstOrder.K14L12A13D12B14D11
open ProjectiveTransport Finset
noncomputable section


theorem witness : ∃ w : Fin 49 → ℚ, TaylorOK (centeredLabels 14) (centeredLabels 12) 2 1
    (withTop univ) (plus 1 w) (plus top cols) :=
  witness_of_batchData (p := 1009) (by decide) 14 12 2 1 (by decide) (by decide)
    cols top U v cache cover keep red reduction chosen chosen_nodup M_rows I_rows packed

#print axioms witness

end
end Conjectures.Erdos.P931.GeneralFirstOrder.K14L12A13D12B14D11
