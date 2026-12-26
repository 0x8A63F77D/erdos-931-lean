module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK14L13A1D1B7D6LocalChecks

@[expose] public section

/-! Mechanically generated actual system 14+13: 1 to 7/6, 42 rows, 54 lower columns, deficit 0, 182 full raw Taylor rows.
Global structural merge: the verified cover, exact reduction, packed inverse data, chosen-column injectivity, pole weights and full needs count are combined by witness_of_batchData into the actual TaylorOK witness. -/
namespace Conjectures.Erdos.P931.GeneralFirstOrder.K14L13A1D1B7D6
open ProjectiveTransport Finset
noncomputable section

theorem witness : ∃ w : Fin 54 → ℚ, TaylorOK (centeredLabels 14) (centeredLabels 13) 1 1
    (withTop univ) (plus 1 w) (plus top cols) :=
  witness_of_batchData (p := 1009) (by decide) 14 13 1 1 (by decide) (by decide)
    cols top U v cache cover keep red reduction chosen chosen_nodup M_rows I_rows packed

#print axioms witness

end
end Conjectures.Erdos.P931.GeneralFirstOrder.K14L13A1D1B7D6
