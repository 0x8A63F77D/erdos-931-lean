module
public import Erdos931.Integer.IntegerDense
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard14PivotData

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

private theorem invRows_checked (i : ℕ) (hi : i < 97) :
    checkCols 1009 i (invRows.getD i []) 0 bCols = true :=
  IntegerDense.cols_at (by decide +kernel) (IntegerDense.full_inv (by decide +kernel)) i hi

theorem invRowCheck0 : checkCols 1009 0 (invRows.getD 0 []) 0 bCols = true :=
  invRows_checked 0 (by decide)
theorem invRowCheck1 : checkCols 1009 1 (invRows.getD 1 []) 0 bCols = true :=
  invRows_checked 1 (by decide)
theorem invRowCheck2 : checkCols 1009 2 (invRows.getD 2 []) 0 bCols = true :=
  invRows_checked 2 (by decide)
theorem invRowCheck3 : checkCols 1009 3 (invRows.getD 3 []) 0 bCols = true :=
  invRows_checked 3 (by decide)
theorem invRowCheck4 : checkCols 1009 4 (invRows.getD 4 []) 0 bCols = true :=
  invRows_checked 4 (by decide)
theorem invRowCheck5 : checkCols 1009 5 (invRows.getD 5 []) 0 bCols = true :=
  invRows_checked 5 (by decide)
theorem invRowCheck6 : checkCols 1009 6 (invRows.getD 6 []) 0 bCols = true :=
  invRows_checked 6 (by decide)
theorem invRowCheck7 : checkCols 1009 7 (invRows.getD 7 []) 0 bCols = true :=
  invRows_checked 7 (by decide)
theorem invRowCheck8 : checkCols 1009 8 (invRows.getD 8 []) 0 bCols = true :=
  invRows_checked 8 (by decide)
theorem invRowCheck9 : checkCols 1009 9 (invRows.getD 9 []) 0 bCols = true :=
  invRows_checked 9 (by decide)
theorem invRowCheck10 : checkCols 1009 10 (invRows.getD 10 []) 0 bCols = true :=
  invRows_checked 10 (by decide)
theorem invRowCheck11 : checkCols 1009 11 (invRows.getD 11 []) 0 bCols = true :=
  invRows_checked 11 (by decide)
theorem invRowCheck12 : checkCols 1009 12 (invRows.getD 12 []) 0 bCols = true :=
  invRows_checked 12 (by decide)
theorem invRowCheck13 : checkCols 1009 13 (invRows.getD 13 []) 0 bCols = true :=
  invRows_checked 13 (by decide)
theorem invRowCheck14 : checkCols 1009 14 (invRows.getD 14 []) 0 bCols = true :=
  invRows_checked 14 (by decide)
theorem invRowCheck15 : checkCols 1009 15 (invRows.getD 15 []) 0 bCols = true :=
  invRows_checked 15 (by decide)
theorem invRowCheck16 : checkCols 1009 16 (invRows.getD 16 []) 0 bCols = true :=
  invRows_checked 16 (by decide)
theorem invRowCheck17 : checkCols 1009 17 (invRows.getD 17 []) 0 bCols = true :=
  invRows_checked 17 (by decide)
theorem invRowCheck18 : checkCols 1009 18 (invRows.getD 18 []) 0 bCols = true :=
  invRows_checked 18 (by decide)
theorem invRowCheck19 : checkCols 1009 19 (invRows.getD 19 []) 0 bCols = true :=
  invRows_checked 19 (by decide)
theorem invRowCheck20 : checkCols 1009 20 (invRows.getD 20 []) 0 bCols = true :=
  invRows_checked 20 (by decide)
theorem invRowCheck21 : checkCols 1009 21 (invRows.getD 21 []) 0 bCols = true :=
  invRows_checked 21 (by decide)
theorem invRowCheck22 : checkCols 1009 22 (invRows.getD 22 []) 0 bCols = true :=
  invRows_checked 22 (by decide)
theorem invRowCheck23 : checkCols 1009 23 (invRows.getD 23 []) 0 bCols = true :=
  invRows_checked 23 (by decide)
theorem invRowCheck24 : checkCols 1009 24 (invRows.getD 24 []) 0 bCols = true :=
  invRows_checked 24 (by decide)

theorem invRowCheck25 : checkCols 1009 25 (invRows.getD 25 []) 0 bCols = true :=
  invRows_checked 25 (by decide)
theorem invRowCheck26 : checkCols 1009 26 (invRows.getD 26 []) 0 bCols = true :=
  invRows_checked 26 (by decide)
theorem invRowCheck27 : checkCols 1009 27 (invRows.getD 27 []) 0 bCols = true :=
  invRows_checked 27 (by decide)
theorem invRowCheck28 : checkCols 1009 28 (invRows.getD 28 []) 0 bCols = true :=
  invRows_checked 28 (by decide)
theorem invRowCheck29 : checkCols 1009 29 (invRows.getD 29 []) 0 bCols = true :=
  invRows_checked 29 (by decide)
theorem invRowCheck30 : checkCols 1009 30 (invRows.getD 30 []) 0 bCols = true :=
  invRows_checked 30 (by decide)
theorem invRowCheck31 : checkCols 1009 31 (invRows.getD 31 []) 0 bCols = true :=
  invRows_checked 31 (by decide)
theorem invRowCheck32 : checkCols 1009 32 (invRows.getD 32 []) 0 bCols = true :=
  invRows_checked 32 (by decide)
theorem invRowCheck33 : checkCols 1009 33 (invRows.getD 33 []) 0 bCols = true :=
  invRows_checked 33 (by decide)
theorem invRowCheck34 : checkCols 1009 34 (invRows.getD 34 []) 0 bCols = true :=
  invRows_checked 34 (by decide)
theorem invRowCheck35 : checkCols 1009 35 (invRows.getD 35 []) 0 bCols = true :=
  invRows_checked 35 (by decide)
theorem invRowCheck36 : checkCols 1009 36 (invRows.getD 36 []) 0 bCols = true :=
  invRows_checked 36 (by decide)
theorem invRowCheck37 : checkCols 1009 37 (invRows.getD 37 []) 0 bCols = true :=
  invRows_checked 37 (by decide)
theorem invRowCheck38 : checkCols 1009 38 (invRows.getD 38 []) 0 bCols = true :=
  invRows_checked 38 (by decide)
theorem invRowCheck39 : checkCols 1009 39 (invRows.getD 39 []) 0 bCols = true :=
  invRows_checked 39 (by decide)
theorem invRowCheck40 : checkCols 1009 40 (invRows.getD 40 []) 0 bCols = true :=
  invRows_checked 40 (by decide)
theorem invRowCheck41 : checkCols 1009 41 (invRows.getD 41 []) 0 bCols = true :=
  invRows_checked 41 (by decide)
theorem invRowCheck42 : checkCols 1009 42 (invRows.getD 42 []) 0 bCols = true :=
  invRows_checked 42 (by decide)
theorem invRowCheck43 : checkCols 1009 43 (invRows.getD 43 []) 0 bCols = true :=
  invRows_checked 43 (by decide)
theorem invRowCheck44 : checkCols 1009 44 (invRows.getD 44 []) 0 bCols = true :=
  invRows_checked 44 (by decide)
theorem invRowCheck45 : checkCols 1009 45 (invRows.getD 45 []) 0 bCols = true :=
  invRows_checked 45 (by decide)
theorem invRowCheck46 : checkCols 1009 46 (invRows.getD 46 []) 0 bCols = true :=
  invRows_checked 46 (by decide)
theorem invRowCheck47 : checkCols 1009 47 (invRows.getD 47 []) 0 bCols = true :=
  invRows_checked 47 (by decide)
theorem invRowCheck48 : checkCols 1009 48 (invRows.getD 48 []) 0 bCols = true :=
  invRows_checked 48 (by decide)
theorem invRowCheck49 : checkCols 1009 49 (invRows.getD 49 []) 0 bCols = true :=
  invRows_checked 49 (by decide)

theorem invRowCheck50 : checkCols 1009 50 (invRows.getD 50 []) 0 bCols = true :=
  invRows_checked 50 (by decide)
theorem invRowCheck51 : checkCols 1009 51 (invRows.getD 51 []) 0 bCols = true :=
  invRows_checked 51 (by decide)
theorem invRowCheck52 : checkCols 1009 52 (invRows.getD 52 []) 0 bCols = true :=
  invRows_checked 52 (by decide)
theorem invRowCheck53 : checkCols 1009 53 (invRows.getD 53 []) 0 bCols = true :=
  invRows_checked 53 (by decide)
theorem invRowCheck54 : checkCols 1009 54 (invRows.getD 54 []) 0 bCols = true :=
  invRows_checked 54 (by decide)
theorem invRowCheck55 : checkCols 1009 55 (invRows.getD 55 []) 0 bCols = true :=
  invRows_checked 55 (by decide)
theorem invRowCheck56 : checkCols 1009 56 (invRows.getD 56 []) 0 bCols = true :=
  invRows_checked 56 (by decide)
theorem invRowCheck57 : checkCols 1009 57 (invRows.getD 57 []) 0 bCols = true :=
  invRows_checked 57 (by decide)
theorem invRowCheck58 : checkCols 1009 58 (invRows.getD 58 []) 0 bCols = true :=
  invRows_checked 58 (by decide)
theorem invRowCheck59 : checkCols 1009 59 (invRows.getD 59 []) 0 bCols = true :=
  invRows_checked 59 (by decide)
theorem invRowCheck60 : checkCols 1009 60 (invRows.getD 60 []) 0 bCols = true :=
  invRows_checked 60 (by decide)
theorem invRowCheck61 : checkCols 1009 61 (invRows.getD 61 []) 0 bCols = true :=
  invRows_checked 61 (by decide)
theorem invRowCheck62 : checkCols 1009 62 (invRows.getD 62 []) 0 bCols = true :=
  invRows_checked 62 (by decide)
theorem invRowCheck63 : checkCols 1009 63 (invRows.getD 63 []) 0 bCols = true :=
  invRows_checked 63 (by decide)
theorem invRowCheck64 : checkCols 1009 64 (invRows.getD 64 []) 0 bCols = true :=
  invRows_checked 64 (by decide)
theorem invRowCheck65 : checkCols 1009 65 (invRows.getD 65 []) 0 bCols = true :=
  invRows_checked 65 (by decide)
theorem invRowCheck66 : checkCols 1009 66 (invRows.getD 66 []) 0 bCols = true :=
  invRows_checked 66 (by decide)
theorem invRowCheck67 : checkCols 1009 67 (invRows.getD 67 []) 0 bCols = true :=
  invRows_checked 67 (by decide)
theorem invRowCheck68 : checkCols 1009 68 (invRows.getD 68 []) 0 bCols = true :=
  invRows_checked 68 (by decide)
theorem invRowCheck69 : checkCols 1009 69 (invRows.getD 69 []) 0 bCols = true :=
  invRows_checked 69 (by decide)
theorem invRowCheck70 : checkCols 1009 70 (invRows.getD 70 []) 0 bCols = true :=
  invRows_checked 70 (by decide)
theorem invRowCheck71 : checkCols 1009 71 (invRows.getD 71 []) 0 bCols = true :=
  invRows_checked 71 (by decide)
theorem invRowCheck72 : checkCols 1009 72 (invRows.getD 72 []) 0 bCols = true :=
  invRows_checked 72 (by decide)
theorem invRowCheck73 : checkCols 1009 73 (invRows.getD 73 []) 0 bCols = true :=
  invRows_checked 73 (by decide)
theorem invRowCheck74 : checkCols 1009 74 (invRows.getD 74 []) 0 bCols = true :=
  invRows_checked 74 (by decide)

theorem invRowCheck75 : checkCols 1009 75 (invRows.getD 75 []) 0 bCols = true :=
  invRows_checked 75 (by decide)
theorem invRowCheck76 : checkCols 1009 76 (invRows.getD 76 []) 0 bCols = true :=
  invRows_checked 76 (by decide)
theorem invRowCheck77 : checkCols 1009 77 (invRows.getD 77 []) 0 bCols = true :=
  invRows_checked 77 (by decide)
theorem invRowCheck78 : checkCols 1009 78 (invRows.getD 78 []) 0 bCols = true :=
  invRows_checked 78 (by decide)
theorem invRowCheck79 : checkCols 1009 79 (invRows.getD 79 []) 0 bCols = true :=
  invRows_checked 79 (by decide)
theorem invRowCheck80 : checkCols 1009 80 (invRows.getD 80 []) 0 bCols = true :=
  invRows_checked 80 (by decide)
theorem invRowCheck81 : checkCols 1009 81 (invRows.getD 81 []) 0 bCols = true :=
  invRows_checked 81 (by decide)
theorem invRowCheck82 : checkCols 1009 82 (invRows.getD 82 []) 0 bCols = true :=
  invRows_checked 82 (by decide)
theorem invRowCheck83 : checkCols 1009 83 (invRows.getD 83 []) 0 bCols = true :=
  invRows_checked 83 (by decide)
theorem invRowCheck84 : checkCols 1009 84 (invRows.getD 84 []) 0 bCols = true :=
  invRows_checked 84 (by decide)
theorem invRowCheck85 : checkCols 1009 85 (invRows.getD 85 []) 0 bCols = true :=
  invRows_checked 85 (by decide)
theorem invRowCheck86 : checkCols 1009 86 (invRows.getD 86 []) 0 bCols = true :=
  invRows_checked 86 (by decide)
theorem invRowCheck87 : checkCols 1009 87 (invRows.getD 87 []) 0 bCols = true :=
  invRows_checked 87 (by decide)
theorem invRowCheck88 : checkCols 1009 88 (invRows.getD 88 []) 0 bCols = true :=
  invRows_checked 88 (by decide)
theorem invRowCheck89 : checkCols 1009 89 (invRows.getD 89 []) 0 bCols = true :=
  invRows_checked 89 (by decide)
theorem invRowCheck90 : checkCols 1009 90 (invRows.getD 90 []) 0 bCols = true :=
  invRows_checked 90 (by decide)
theorem invRowCheck91 : checkCols 1009 91 (invRows.getD 91 []) 0 bCols = true :=
  invRows_checked 91 (by decide)
theorem invRowCheck92 : checkCols 1009 92 (invRows.getD 92 []) 0 bCols = true :=
  invRows_checked 92 (by decide)
theorem invRowCheck93 : checkCols 1009 93 (invRows.getD 93 []) 0 bCols = true :=
  invRows_checked 93 (by decide)
theorem invRowCheck94 : checkCols 1009 94 (invRows.getD 94 []) 0 bCols = true :=
  invRows_checked 94 (by decide)
theorem invRowCheck95 : checkCols 1009 95 (invRows.getD 95 []) 0 bCols = true :=
  invRows_checked 95 (by decide)
theorem invRowCheck96 : checkCols 1009 96 (invRows.getD 96 []) 0 bCols = true :=
  invRows_checked 96 (by decide)
end
end Conjectures.Erdos.P931.IntegerK21L3D9
