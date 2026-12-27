module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 16+3, integer slope 7: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK16L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 84→Col 5 := fun i =>
  (if i.val < 42 then
      (if i.val < 21 then
      (if i.val < 10 then
      (if i.val < 5 then
      (if i.val < 2 then
      (if i.val < 1 then
      ⟨0,0,0,by decide⟩
    else
      ⟨2,0,0,by decide⟩)
    else
      (if i.val < 3 then
      ⟨4,0,0,by decide⟩
    else
      (if i.val < 4 then
      ⟨6,0,0,by decide⟩
    else
      ⟨8,0,0,by decide⟩)))
    else
      (if i.val < 7 then
      (if i.val < 6 then
      ⟨10,0,0,by decide⟩
    else
      ⟨12,0,0,by decide⟩)
    else
      (if i.val < 8 then
      ⟨14,0,0,by decide⟩
    else
      (if i.val < 9 then
      ⟨16,0,0,by decide⟩
    else
      ⟨18,0,0,by decide⟩))))
    else
      (if i.val < 15 then
      (if i.val < 12 then
      (if i.val < 11 then
      ⟨20,0,0,by decide⟩
    else
      ⟨22,0,0,by decide⟩)
    else
      (if i.val < 13 then
      ⟨0,2,0,by decide⟩
    else
      (if i.val < 14 then
      ⟨2,2,0,by decide⟩
    else
      ⟨4,2,0,by decide⟩)))
    else
      (if i.val < 18 then
      (if i.val < 16 then
      ⟨6,2,0,by decide⟩
    else
      (if i.val < 17 then
      ⟨8,2,0,by decide⟩
    else
      ⟨1,0,1,by decide⟩))
    else
      (if i.val < 19 then
      ⟨3,0,1,by decide⟩
    else
      (if i.val < 20 then
      ⟨5,0,1,by decide⟩
    else
      ⟨7,0,1,by decide⟩)))))
    else
      (if i.val < 31 then
      (if i.val < 26 then
      (if i.val < 23 then
      (if i.val < 22 then
      ⟨9,0,1,by decide⟩
    else
      ⟨11,0,1,by decide⟩)
    else
      (if i.val < 24 then
      ⟨13,0,1,by decide⟩
    else
      (if i.val < 25 then
      ⟨15,0,1,by decide⟩
    else
      ⟨17,0,1,by decide⟩)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      ⟨19,0,1,by decide⟩
    else
      ⟨21,0,1,by decide⟩)
    else
      (if i.val < 29 then
      ⟨1,2,1,by decide⟩
    else
      (if i.val < 30 then
      ⟨3,2,1,by decide⟩
    else
      ⟨5,2,1,by decide⟩))))
    else
      (if i.val < 36 then
      (if i.val < 33 then
      (if i.val < 32 then
      ⟨7,2,1,by decide⟩
    else
      ⟨0,0,2,by decide⟩)
    else
      (if i.val < 34 then
      ⟨2,0,2,by decide⟩
    else
      (if i.val < 35 then
      ⟨4,0,2,by decide⟩
    else
      ⟨6,0,2,by decide⟩)))
    else
      (if i.val < 39 then
      (if i.val < 37 then
      ⟨8,0,2,by decide⟩
    else
      (if i.val < 38 then
      ⟨10,0,2,by decide⟩
    else
      ⟨12,0,2,by decide⟩))
    else
      (if i.val < 40 then
      ⟨14,0,2,by decide⟩
    else
      (if i.val < 41 then
      ⟨16,0,2,by decide⟩
    else
      ⟨18,0,2,by decide⟩))))))
    else
      (if i.val < 63 then
      (if i.val < 52 then
      (if i.val < 47 then
      (if i.val < 44 then
      (if i.val < 43 then
      ⟨20,0,2,by decide⟩
    else
      ⟨0,2,2,by decide⟩)
    else
      (if i.val < 45 then
      ⟨2,2,2,by decide⟩
    else
      (if i.val < 46 then
      ⟨4,2,2,by decide⟩
    else
      ⟨6,2,2,by decide⟩)))
    else
      (if i.val < 49 then
      (if i.val < 48 then
      ⟨1,0,3,by decide⟩
    else
      ⟨3,0,3,by decide⟩)
    else
      (if i.val < 50 then
      ⟨5,0,3,by decide⟩
    else
      (if i.val < 51 then
      ⟨7,0,3,by decide⟩
    else
      ⟨9,0,3,by decide⟩))))
    else
      (if i.val < 57 then
      (if i.val < 54 then
      (if i.val < 53 then
      ⟨11,0,3,by decide⟩
    else
      ⟨13,0,3,by decide⟩)
    else
      (if i.val < 55 then
      ⟨15,0,3,by decide⟩
    else
      (if i.val < 56 then
      ⟨17,0,3,by decide⟩
    else
      ⟨19,0,3,by decide⟩)))
    else
      (if i.val < 60 then
      (if i.val < 58 then
      ⟨1,2,3,by decide⟩
    else
      (if i.val < 59 then
      ⟨3,2,3,by decide⟩
    else
      ⟨5,2,3,by decide⟩))
    else
      (if i.val < 61 then
      ⟨0,0,4,by decide⟩
    else
      (if i.val < 62 then
      ⟨2,0,4,by decide⟩
    else
      ⟨4,0,4,by decide⟩)))))
    else
      (if i.val < 73 then
      (if i.val < 68 then
      (if i.val < 65 then
      (if i.val < 64 then
      ⟨6,0,4,by decide⟩
    else
      ⟨8,0,4,by decide⟩)
    else
      (if i.val < 66 then
      ⟨10,0,4,by decide⟩
    else
      (if i.val < 67 then
      ⟨12,0,4,by decide⟩
    else
      ⟨14,0,4,by decide⟩)))
    else
      (if i.val < 70 then
      (if i.val < 69 then
      ⟨16,0,4,by decide⟩
    else
      ⟨18,0,4,by decide⟩)
    else
      (if i.val < 71 then
      ⟨0,2,4,by decide⟩
    else
      (if i.val < 72 then
      ⟨2,2,4,by decide⟩
    else
      ⟨4,2,4,by decide⟩))))
    else
      (if i.val < 78 then
      (if i.val < 75 then
      (if i.val < 74 then
      ⟨1,0,5,by decide⟩
    else
      ⟨3,0,5,by decide⟩)
    else
      (if i.val < 76 then
      ⟨5,0,5,by decide⟩
    else
      (if i.val < 77 then
      ⟨7,0,5,by decide⟩
    else
      ⟨9,0,5,by decide⟩)))
    else
      (if i.val < 81 then
      (if i.val < 79 then
      ⟨11,0,5,by decide⟩
    else
      (if i.val < 80 then
      ⟨13,0,5,by decide⟩
    else
      ⟨15,0,5,by decide⟩))
    else
      (if i.val < 82 then
      ⟨17,0,5,by decide⟩
    else
      (if i.val < 83 then
      ⟨1,2,5,by decide⟩
    else
      ⟨3,2,5,by decide⟩)))))))
def rowRow0 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 8 then
      (1:ℤ)
    else
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (1664719257600:ℤ)))
    else
      (if j.val < 19 then
      (1664719257600:ℤ)
    else
      (if j.val < 20 then
      (1664719257600:ℤ)
    else
      (1664719257600:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (1664719257600:ℤ)
    else
      (1664719257600:ℤ))
    else
      (if j.val < 24 then
      (1664719257600:ℤ)
    else
      (if j.val < 25 then
      (1664719257600:ℤ)
    else
      (1664719257600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1664719257600:ℤ)
    else
      (1664719257600:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (2771290206624295157760000:ℤ))
    else
      (if j.val < 34 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 35 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 38 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ)))
    else
      (if j.val < 40 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 41 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (2771290206624295157760000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (4613420175365747237149502078976000000:ℤ))
    else
      (if j.val < 50 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (if j.val < 51 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (4613420175365747237149502078976000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (4613420175365747237149502078976000000:ℤ))
    else
      (if j.val < 55 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (if j.val < 56 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (4613420175365747237149502078976000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (if j.val < 62 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))
    else
      (if j.val < 66 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (if j.val < 67 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (12785126151034033662377100506359359842155769899253760000000000:ℤ))
    else
      (if j.val < 76 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (if j.val < 77 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (12785126151034033662377100506359359842155769899253760000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (if j.val < 80 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)))
    else
      (if j.val < 82 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow1 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 19 then
      (1:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (1:ℤ)
    else
      (if j.val < 25 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (3329438515200:ℤ))
    else
      (if j.val < 34 then
      (3329438515200:ℤ)
    else
      (if j.val < 35 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (3329438515200:ℤ)
    else
      (if j.val < 38 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ)))
    else
      (if j.val < 40 then
      (3329438515200:ℤ)
    else
      (if j.val < 41 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (3329438515200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (8313870619872885473280000:ℤ)
    else
      (8313870619872885473280000:ℤ))
    else
      (if j.val < 50 then
      (8313870619872885473280000:ℤ)
    else
      (if j.val < 51 then
      (8313870619872885473280000:ℤ)
    else
      (8313870619872885473280000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (8313870619872885473280000:ℤ)
    else
      (8313870619872885473280000:ℤ))
    else
      (if j.val < 55 then
      (8313870619872885473280000:ℤ)
    else
      (if j.val < 56 then
      (8313870619872885473280000:ℤ)
    else
      (8313870619872885473280000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (18453680701462988948598008315904000000:ℤ)
    else
      (if j.val < 62 then
      (18453680701462988948598008315904000000:ℤ)
    else
      (18453680701462988948598008315904000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (18453680701462988948598008315904000000:ℤ)
    else
      (18453680701462988948598008315904000000:ℤ))
    else
      (if j.val < 66 then
      (18453680701462988948598008315904000000:ℤ)
    else
      (if j.val < 67 then
      (18453680701462988948598008315904000000:ℤ)
    else
      (18453680701462988948598008315904000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (18453680701462988948598008315904000000:ℤ)
    else
      (18453680701462988948598008315904000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (38400247046658642745483851205612916441088000000000:ℤ)
    else
      (38400247046658642745483851205612916441088000000000:ℤ))
    else
      (if j.val < 76 then
      (38400247046658642745483851205612916441088000000000:ℤ)
    else
      (if j.val < 77 then
      (38400247046658642745483851205612916441088000000000:ℤ)
    else
      (38400247046658642745483851205612916441088000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (38400247046658642745483851205612916441088000000000:ℤ)
    else
      (if j.val < 80 then
      (38400247046658642745483851205612916441088000000000:ℤ)
    else
      (38400247046658642745483851205612916441088000000000:ℤ)))
    else
      (if j.val < 82 then
      (38400247046658642745483851205612916441088000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow2 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 8 then
      (1:ℤ)
    else
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (3329438515200:ℤ)))
    else
      (if j.val < 19 then
      (3329438515200:ℤ)
    else
      (if j.val < 20 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ))
    else
      (if j.val < 24 then
      (3329438515200:ℤ)
    else
      (if j.val < 25 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (3329438515200:ℤ)
    else
      (3329438515200:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (11085160826497180631040000:ℤ))
    else
      (if j.val < 34 then
      (11085160826497180631040000:ℤ)
    else
      (if j.val < 35 then
      (11085160826497180631040000:ℤ)
    else
      (11085160826497180631040000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (11085160826497180631040000:ℤ)
    else
      (if j.val < 38 then
      (11085160826497180631040000:ℤ)
    else
      (11085160826497180631040000:ℤ)))
    else
      (if j.val < 40 then
      (11085160826497180631040000:ℤ)
    else
      (if j.val < 41 then
      (11085160826497180631040000:ℤ)
    else
      (11085160826497180631040000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (11085160826497180631040000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (36907361402925977897196016631808000000:ℤ)
    else
      (36907361402925977897196016631808000000:ℤ))
    else
      (if j.val < 50 then
      (36907361402925977897196016631808000000:ℤ)
    else
      (if j.val < 51 then
      (36907361402925977897196016631808000000:ℤ)
    else
      (36907361402925977897196016631808000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (36907361402925977897196016631808000000:ℤ)
    else
      (36907361402925977897196016631808000000:ℤ))
    else
      (if j.val < 55 then
      (36907361402925977897196016631808000000:ℤ)
    else
      (if j.val < 56 then
      (36907361402925977897196016631808000000:ℤ)
    else
      (36907361402925977897196016631808000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (if j.val < 62 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (122880790549307656785548323857961332611481600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (122880790549307656785548323857961332611481600000000:ℤ))
    else
      (if j.val < 66 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (if j.val < 67 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (122880790549307656785548323857961332611481600000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (122880790549307656785548323857961332611481600000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)
    else
      (409124036833089077196067216203499514948984636776120320000000000:ℤ))
    else
      (if j.val < 76 then
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)
    else
      (if j.val < 77 then
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)
    else
      (409124036833089077196067216203499514948984636776120320000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)
    else
      (if j.val < 80 then
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)
    else
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)))
    else
      (if j.val < 82 then
      (409124036833089077196067216203499514948984636776120320000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow3 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 8 then
      (1:ℤ)
    else
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (-832359628800:ℤ)))
    else
      (if j.val < 19 then
      (-832359628800:ℤ)
    else
      (if j.val < 20 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ))
    else
      (if j.val < 24 then
      (-832359628800:ℤ)
    else
      (if j.val < 25 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-832359628800:ℤ)
    else
      (-832359628800:ℤ))
    else
      (if j.val < 29 then
      (-3329438515200:ℤ)
    else
      (if j.val < 30 then
      (-3329438515200:ℤ)
    else
      (-3329438515200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-3329438515200:ℤ)
    else
      (692822551656073789440000:ℤ))
    else
      (if j.val < 34 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 35 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 38 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))
    else
      (if j.val < 40 then
      (692822551656073789440000:ℤ)
    else
      (if j.val < 41 then
      (692822551656073789440000:ℤ)
    else
      (692822551656073789440000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (692822551656073789440000:ℤ)
    else
      (2771290206624295157760000:ℤ))
    else
      (if j.val < 45 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 46 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (-576677521920718404643687759872000000:ℤ))
    else
      (if j.val < 50 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 51 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (-576677521920718404643687759872000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (-576677521920718404643687759872000000:ℤ))
    else
      (if j.val < 55 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (if j.val < 56 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (-576677521920718404643687759872000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (if j.val < 59 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (-2306710087682873618574751039488000000:ℤ)))
    else
      (if j.val < 61 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 62 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))
    else
      (if j.val < 66 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (if j.val < 67 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (480003088083233034318548140070161455513600000000:ℤ)
    else
      (480003088083233034318548140070161455513600000000:ℤ))
    else
      (if j.val < 71 then
      (1920012352332932137274192560280645822054400000000:ℤ)
    else
      (if j.val < 72 then
      (1920012352332932137274192560280645822054400000000:ℤ)
    else
      (1920012352332932137274192560280645822054400000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (-399535192219813551949284390823729995067367809351680000000000:ℤ))
    else
      (if j.val < 76 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (if j.val < 77 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (-399535192219813551949284390823729995067367809351680000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (if j.val < 80 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)))
    else
      (if j.val < 82 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (if j.val < 83 then
      (-1598140768879254207797137563294919980269471237406720000000000:ℤ)
    else
      (-1598140768879254207797137563294919980269471237406720000000000:ℤ))))))))
def rowRow4 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 19 then
      (1:ℤ)
    else
      (if j.val < 20 then
      (1:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 24 then
      (1:ℤ)
    else
      (if j.val < 25 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 29 then
      (4:ℤ)
    else
      (if j.val < 30 then
      (4:ℤ)
    else
      (4:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (4:ℤ)
    else
      (-1664719257600:ℤ))
    else
      (if j.val < 34 then
      (-1664719257600:ℤ)
    else
      (if j.val < 35 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (-1664719257600:ℤ)
    else
      (if j.val < 38 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ)))
    else
      (if j.val < 40 then
      (-1664719257600:ℤ)
    else
      (if j.val < 41 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (-1664719257600:ℤ)
    else
      (-6658877030400:ℤ))
    else
      (if j.val < 45 then
      (-6658877030400:ℤ)
    else
      (if j.val < 46 then
      (-6658877030400:ℤ)
    else
      (-6658877030400:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (2078467654968221368320000:ℤ)
    else
      (2078467654968221368320000:ℤ))
    else
      (if j.val < 50 then
      (2078467654968221368320000:ℤ)
    else
      (if j.val < 51 then
      (2078467654968221368320000:ℤ)
    else
      (2078467654968221368320000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2078467654968221368320000:ℤ)
    else
      (2078467654968221368320000:ℤ))
    else
      (if j.val < 55 then
      (2078467654968221368320000:ℤ)
    else
      (if j.val < 56 then
      (2078467654968221368320000:ℤ)
    else
      (2078467654968221368320000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (8313870619872885473280000:ℤ)
    else
      (if j.val < 59 then
      (8313870619872885473280000:ℤ)
    else
      (8313870619872885473280000:ℤ)))
    else
      (if j.val < 61 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (if j.val < 62 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (-2306710087682873618574751039488000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (-2306710087682873618574751039488000000:ℤ))
    else
      (if j.val < 66 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (if j.val < 67 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (-2306710087682873618574751039488000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (-2306710087682873618574751039488000000:ℤ))
    else
      (if j.val < 71 then
      (-9226840350731494474299004157952000000:ℤ)
    else
      (if j.val < 72 then
      (-9226840350731494474299004157952000000:ℤ)
    else
      (-9226840350731494474299004157952000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (2400015440416165171592740700350807277568000000000:ℤ)
    else
      (2400015440416165171592740700350807277568000000000:ℤ))
    else
      (if j.val < 76 then
      (2400015440416165171592740700350807277568000000000:ℤ)
    else
      (if j.val < 77 then
      (2400015440416165171592740700350807277568000000000:ℤ)
    else
      (2400015440416165171592740700350807277568000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (2400015440416165171592740700350807277568000000000:ℤ)
    else
      (if j.val < 80 then
      (2400015440416165171592740700350807277568000000000:ℤ)
    else
      (2400015440416165171592740700350807277568000000000:ℤ)))
    else
      (if j.val < 82 then
      (2400015440416165171592740700350807277568000000000:ℤ)
    else
      (if j.val < 83 then
      (9600061761664660686370962801403229110272000000000:ℤ)
    else
      (9600061761664660686370962801403229110272000000000:ℤ))))))))
def rowRow5 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 3 then
      (1:ℤ)
    else
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 8 then
      (1:ℤ)
    else
      (if j.val < 9 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (-1664719257600:ℤ)))
    else
      (if j.val < 19 then
      (-1664719257600:ℤ)
    else
      (if j.val < 20 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ))
    else
      (if j.val < 24 then
      (-1664719257600:ℤ)
    else
      (if j.val < 25 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-1664719257600:ℤ)
    else
      (-1664719257600:ℤ))
    else
      (if j.val < 29 then
      (-6658877030400:ℤ)
    else
      (if j.val < 30 then
      (-6658877030400:ℤ)
    else
      (-6658877030400:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-6658877030400:ℤ)
    else
      (2771290206624295157760000:ℤ))
    else
      (if j.val < 34 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 35 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 38 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ)))
    else
      (if j.val < 40 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 41 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (2771290206624295157760000:ℤ)
    else
      (11085160826497180631040000:ℤ))
    else
      (if j.val < 45 then
      (11085160826497180631040000:ℤ)
    else
      (if j.val < 46 then
      (11085160826497180631040000:ℤ)
    else
      (11085160826497180631040000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-4613420175365747237149502078976000000:ℤ)
    else
      (-4613420175365747237149502078976000000:ℤ))
    else
      (if j.val < 50 then
      (-4613420175365747237149502078976000000:ℤ)
    else
      (if j.val < 51 then
      (-4613420175365747237149502078976000000:ℤ)
    else
      (-4613420175365747237149502078976000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-4613420175365747237149502078976000000:ℤ)
    else
      (-4613420175365747237149502078976000000:ℤ))
    else
      (if j.val < 55 then
      (-4613420175365747237149502078976000000:ℤ)
    else
      (if j.val < 56 then
      (-4613420175365747237149502078976000000:ℤ)
    else
      (-4613420175365747237149502078976000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-18453680701462988948598008315904000000:ℤ)
    else
      (if j.val < 59 then
      (-18453680701462988948598008315904000000:ℤ)
    else
      (-18453680701462988948598008315904000000:ℤ)))
    else
      (if j.val < 61 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (if j.val < 62 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))
    else
      (if j.val < 66 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (if j.val < 67 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ))
    else
      (if j.val < 71 then
      (30720197637326914196387080964490333152870400000000:ℤ)
    else
      (if j.val < 72 then
      (30720197637326914196387080964490333152870400000000:ℤ)
    else
      (30720197637326914196387080964490333152870400000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ))
    else
      (if j.val < 76 then
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (if j.val < 77 then
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (if j.val < 80 then
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)))
    else
      (if j.val < 82 then
      (-12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (if j.val < 83 then
      (-51140504604136134649508402025437439368623079597015040000000000:ℤ)
    else
      (-51140504604136134649508402025437439368623079597015040000000000:ℤ))))))))
def rowRow6 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (4:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (-3329438515200:ℤ)
    else
      (if j.val < 30 then
      (-3329438515200:ℤ)
    else
      (-3329438515200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-3329438515200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (2771290206624295157760000:ℤ))
    else
      (if j.val < 45 then
      (2771290206624295157760000:ℤ)
    else
      (if j.val < 46 then
      (2771290206624295157760000:ℤ)
    else
      (2771290206624295157760000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (if j.val < 59 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (-2306710087682873618574751039488000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (1920012352332932137274192560280645822054400000000:ℤ)
    else
      (if j.val < 72 then
      (1920012352332932137274192560280645822054400000000:ℤ)
    else
      (1920012352332932137274192560280645822054400000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (0:ℤ)
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (-1598140768879254207797137563294919980269471237406720000000000:ℤ)
    else
      (-1598140768879254207797137563294919980269471237406720000000000:ℤ))))))))
def rowRow7 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 3 then
      (4:ℤ)
    else
      (if j.val < 4 then
      (6:ℤ)
    else
      (8:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (10:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 8 then
      (14:ℤ)
    else
      (if j.val < 9 then
      (16:ℤ)
    else
      (18:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (20:ℤ)
    else
      (22:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (1664719257600:ℤ)))
    else
      (if j.val < 19 then
      (4994157772800:ℤ)
    else
      (if j.val < 20 then
      (8323596288000:ℤ)
    else
      (11653034803200:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (14982473318400:ℤ)
    else
      (18311911833600:ℤ))
    else
      (if j.val < 24 then
      (21641350348800:ℤ)
    else
      (if j.val < 25 then
      (24970788864000:ℤ)
    else
      (28300227379200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (31629665894400:ℤ)
    else
      (34959104409600:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (5542580413248590315520000:ℤ)
    else
      (if j.val < 35 then
      (11085160826497180631040000:ℤ)
    else
      (16627741239745770946560000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (22170321652994361262080000:ℤ)
    else
      (if j.val < 38 then
      (27712902066242951577600000:ℤ)
    else
      (33255482479491541893120000:ℤ)))
    else
      (if j.val < 40 then
      (38798062892740132208640000:ℤ)
    else
      (if j.val < 41 then
      (44340643305988722524160000:ℤ)
    else
      (49883223719237312839680000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (55425804132485903155200000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (4613420175365747237149502078976000000:ℤ)
    else
      (13840260526097241711448506236928000000:ℤ))
    else
      (if j.val < 50 then
      (23067100876828736185747510394880000000:ℤ)
    else
      (if j.val < 51 then
      (32293941227560230660046514552832000000:ℤ)
    else
      (41520781578291725134345518710784000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (50747621929023219608644522868736000000:ℤ)
    else
      (59974462279754714082943527026688000000:ℤ))
    else
      (if j.val < 55 then
      (69201302630486208557242531184640000000:ℤ)
    else
      (if j.val < 56 then
      (78428142981217703031541535342592000000:ℤ)
    else
      (87654983331949197505840539500544000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (15360098818663457098193540482245166576435200000000:ℤ)
    else
      (30720197637326914196387080964490333152870400000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (46080296455990371294580621446735499729305600000000:ℤ)
    else
      (61440395274653828392774161928980666305740800000000:ℤ))
    else
      (if j.val < 66 then
      (76800494093317285490967702411225832882176000000000:ℤ)
    else
      (if j.val < 67 then
      (92160592911980742589161242893470999458611200000000:ℤ)
    else
      (107520691730644199687354783375716166035046400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (122880790549307656785548323857961332611481600000000:ℤ)
    else
      (138240889367971113883741864340206499187916800000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (12785126151034033662377100506359359842155769899253760000000000:ℤ)
    else
      (38355378453102100987131301519078079526467309697761280000000000:ℤ))
    else
      (if j.val < 76 then
      (63925630755170168311885502531796799210778849496268800000000000:ℤ)
    else
      (if j.val < 77 then
      (89495883057238235636639703544515518895090389294776320000000000:ℤ)
    else
      (115066135359306302961393904557234238579401929093283840000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (140636387661374370286148105569952958263713468891791360000000000:ℤ)
    else
      (if j.val < 80 then
      (166206639963442437610902306582671677948025008690298880000000000:ℤ)
    else
      (191776892265510504935656507595390397632336548488806400000000000:ℤ)))
    else
      (if j.val < 82 then
      (217347144567578572260410708608109117316648088287313920000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow8 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 3 then
      (4:ℤ)
    else
      (if j.val < 4 then
      (6:ℤ)
    else
      (8:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (10:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 8 then
      (14:ℤ)
    else
      (if j.val < 9 then
      (16:ℤ)
    else
      (18:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (20:ℤ)
    else
      (22:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (8:ℤ)
    else
      (16:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (24:ℤ)
    else
      (if j.val < 17 then
      (32:ℤ)
    else
      (-832359628800:ℤ)))
    else
      (if j.val < 19 then
      (-2497078886400:ℤ)
    else
      (if j.val < 20 then
      (-4161798144000:ℤ)
    else
      (-5826517401600:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-7491236659200:ℤ)
    else
      (-9155955916800:ℤ))
    else
      (if j.val < 24 then
      (-10820675174400:ℤ)
    else
      (if j.val < 25 then
      (-12485394432000:ℤ)
    else
      (-14150113689600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-15814832947200:ℤ)
    else
      (-17479552204800:ℤ))
    else
      (if j.val < 29 then
      (-3329438515200:ℤ)
    else
      (if j.val < 30 then
      (-9988315545600:ℤ)
    else
      (-16647192576000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-23306069606400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (1385645103312147578880000:ℤ)
    else
      (if j.val < 35 then
      (2771290206624295157760000:ℤ)
    else
      (4156935309936442736640000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (5542580413248590315520000:ℤ)
    else
      (if j.val < 38 then
      (6928225516560737894400000:ℤ)
    else
      (8313870619872885473280000:ℤ)))
    else
      (if j.val < 40 then
      (9699515723185033052160000:ℤ)
    else
      (if j.val < 41 then
      (11085160826497180631040000:ℤ)
    else
      (12470805929809328209920000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (13856451033121475788800000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (5542580413248590315520000:ℤ)
    else
      (if j.val < 46 then
      (11085160826497180631040000:ℤ)
    else
      (16627741239745770946560000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-576677521920718404643687759872000000:ℤ)
    else
      (-1730032565762155213931063279616000000:ℤ))
    else
      (if j.val < 50 then
      (-2883387609603592023218438799360000000:ℤ)
    else
      (if j.val < 51 then
      (-4036742653445028832505814319104000000:ℤ)
    else
      (-5190097697286465641793189838848000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-6343452741127902451080565358592000000:ℤ)
    else
      (-7496807784969339260367940878336000000:ℤ))
    else
      (if j.val < 55 then
      (-8650162828810776069655316398080000000:ℤ)
    else
      (if j.val < 56 then
      (-9803517872652212878942691917824000000:ℤ)
    else
      (-10956872916493649688230067437568000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-2306710087682873618574751039488000000:ℤ)
    else
      (if j.val < 59 then
      (-6920130263048620855724253118464000000:ℤ)
    else
      (-11533550438414368092873755197440000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (960006176166466068637096280140322911027200000000:ℤ)
    else
      (1920012352332932137274192560280645822054400000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (2880018528499398205911288840420968733081600000000:ℤ)
    else
      (3840024704665864274548385120561291644108800000000:ℤ))
    else
      (if j.val < 66 then
      (4800030880832330343185481400701614555136000000000:ℤ)
    else
      (if j.val < 67 then
      (5760037056998796411822577680841937466163200000000:ℤ)
    else
      (6720043233165262480459673960982260377190400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (7680049409331728549096770241122583288217600000000:ℤ)
    else
      (8640055585498194617733866521262906199244800000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (3840024704665864274548385120561291644108800000000:ℤ)
    else
      (7680049409331728549096770241122583288217600000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-399535192219813551949284390823729995067367809351680000000000:ℤ)
    else
      (-1198605576659440655847853172471189985202103428055040000000000:ℤ))
    else
      (if j.val < 76 then
      (-1997675961099067759746421954118649975336839046758400000000000:ℤ)
    else
      (if j.val < 77 then
      (-2796746345538694863644990735766109965471574665461760000000000:ℤ)
    else
      (-3595816729978321967543559517413569955606310284165120000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-4394887114417949071442128299061029945741045902868480000000000:ℤ)
    else
      (if j.val < 80 then
      (-5193957498857576175340697080708489935875781521571840000000000:ℤ)
    else
      (-5993027883297203279239265862355949926010517140275200000000000:ℤ)))
    else
      (if j.val < 82 then
      (-6792098267736830383137834644003409916145252758978560000000000:ℤ)
    else
      (if j.val < 83 then
      (-1598140768879254207797137563294919980269471237406720000000000:ℤ)
    else
      (-4794422306637762623391412689884759940808413712220160000000000:ℤ))))))))
def rowRow9 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (-6421059993600:ℤ)))
    else
      (if j.val < 19 then
      (-57789539942400:ℤ)
    else
      (if j.val < 20 then
      (-520105859481600:ℤ)
    else
      (-4680952735334400:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-42128574618009600:ℤ)
    else
      (-379157171562086400:ℤ))
    else
      (if j.val < 24 then
      (-3412414544058777600:ℤ)
    else
      (if j.val < 25 then
      (-30711730896528998400:ℤ)
    else
      (-276405578068760985600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-2487650202618848870400:ℤ)
    else
      (-22388851823569639833600:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (4581112382378936893440000:ℤ))
    else
      (if j.val < 34 then
      (41230011441410432040960000:ℤ)
    else
      (if j.val < 35 then
      (371070102972693888368640000:ℤ)
    else
      (3339630926754244995317760000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (30056678340788204957859840000:ℤ)
    else
      (if j.val < 38 then
      (270510105067093844620738560000:ℤ)
    else
      (2434590945603844601586647040000:ℤ)))
    else
      (if j.val < 40 then
      (21911318510434601414279823360000:ℤ)
    else
      (if j.val < 41 then
      (197201866593911412728518410240000:ℤ)
    else
      (1774816799345202714556665692160000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (15973351194106824431009991229440000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-29415597444678977281766650281984000000:ℤ)
    else
      (-264740377002110795535899852537856000000:ℤ))
    else
      (if j.val < 50 then
      (-2382663393018997159823098672840704000000:ℤ)
    else
      (if j.val < 51 then
      (-21443970537170974438407888055566336000000:ℤ)
    else
      (-192995734834538769945670992500097024000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-1736961613510848929511038932500873216000000:ℤ)
    else
      (-15632654521597640365599350392507858944000000:ℤ))
    else
      (if j.val < 55 then
      (-140693890694378763290394153532570730496000000:ℤ)
    else
      (if j.val < 56 then
      (-1266245016249408869613547381793136574464000000:ℤ)
    else
      (-11396205146244679826521926436138229170176000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (20986590659985618913212790317369957915033600000000:ℤ)
    else
      (if j.val < 62 then
      (188879315939870570218915112856329621235302400000000:ℤ)
    else
      (1699913843458835131970236015706966591117721600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (15299224591129516187732124141362699320059494400000000:ℤ)
    else
      (137693021320165645689589117272264293880535449600000000:ℤ))
    else
      (if j.val < 66 then
      (1239237191881490811206302055450378644924819046400000000:ℤ)
    else
      (if j.val < 67 then
      (11153134726933417300856718499053407804323371417600000000:ℤ)
    else
      (100378212542400755707710466491480670238910342758400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (903403912881606801369394198423326032150193084825600000000:ℤ)
    else
      (8130635215934461212324547785809934289351737763430400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-134756157688893077954966158350689683938737916959784960000000000:ℤ)
    else
      (-1212805419200037701594695425156207155448641252638064640000000000:ℤ))
    else
      (if j.val < 76 then
      (-10915248772800339314352258826405864399037771273742581760000000000:ℤ)
    else
      (if j.val < 77 then
      (-98237238955203053829170329437652779591339941463683235840000000000:ℤ)
    else
      (-884135150596827484462532964938875016322059473173149122560000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-7957216355371447360162796684449875146898535258558342103040000000000:ℤ)
    else
      (if j.val < 80 then
      (-71614947198343026241465170160048876322086817327025078927360000000000:ℤ)
    else
      (-644534524785087236173186531440439886898781355943225710346240000000000:ℤ)))
    else
      (if j.val < 82 then
      (-5800810723065785125558678782963958982089032203489031393116160000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow10 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (3:ℤ)))
    else
      (if j.val < 19 then
      (27:ℤ)
    else
      (if j.val < 20 then
      (243:ℤ)
    else
      (2187:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (19683:ℤ)
    else
      (177147:ℤ))
    else
      (if j.val < 24 then
      (1594323:ℤ)
    else
      (if j.val < 25 then
      (14348907:ℤ)
    else
      (129140163:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1162261467:ℤ)
    else
      (10460353203:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (-4280706662400:ℤ))
    else
      (if j.val < 34 then
      (-38526359961600:ℤ)
    else
      (if j.val < 35 then
      (-346737239654400:ℤ)
    else
      (-3120635156889600:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (-28085716412006400:ℤ)
    else
      (if j.val < 38 then
      (-252771447708057600:ℤ)
    else
      (-2274943029372518400:ℤ)))
    else
      (if j.val < 40 then
      (-20474487264352665600:ℤ)
    else
      (if j.val < 41 then
      (-184270385379173990400:ℤ)
    else
      (-1658433468412565913600:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (-14925901215713093222400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (41230011441410432040960000:ℤ)
    else
      (371070102972693888368640000:ℤ))
    else
      (if j.val < 50 then
      (3339630926754244995317760000:ℤ)
    else
      (if j.val < 51 then
      (30056678340788204957859840000:ℤ)
    else
      (270510105067093844620738560000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2434590945603844601586647040000:ℤ)
    else
      (21911318510434601414279823360000:ℤ))
    else
      (if j.val < 55 then
      (197201866593911412728518410240000:ℤ)
    else
      (if j.val < 56 then
      (1774816799345202714556665692160000:ℤ)
    else
      (15973351194106824431009991229440000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (-39220796592905303042355533709312000000:ℤ)
    else
      (if j.val < 62 then
      (-352987169336147727381199803383808000000:ℤ)
    else
      (-3176884524025329546430798230454272000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-28591960716227965917877184074088448000000:ℤ)
    else
      (-257327646446051693260894656666796032000000:ℤ))
    else
      (if j.val < 66 then
      (-2315948818014465239348051910001164288000000:ℤ)
    else
      (if j.val < 67 then
      (-20843539362130187154132467190010478592000000:ℤ)
    else
      (-187591854259171684387192204710094307328000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (-1688326688332545159484729842390848765952000000:ℤ)
    else
      (-15194940194992906435362568581517638893568000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (314798859899784283698191854760549368725504000000000:ℤ)
    else
      (2833189739098058553283726692844944318529536000000000:ℤ))
    else
      (if j.val < 76 then
      (25498707651882526979553540235604498866765824000000000:ℤ)
    else
      (if j.val < 77 then
      (229488368866942742815981862120440489800892416000000000:ℤ)
    else
      (2065395319802484685343836759083964408208031744000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (18588557878222362168094530831755679673872285696000000000:ℤ)
    else
      (if j.val < 80 then
      (167297020904001259512850777485801117064850571264000000000:ℤ)
    else
      (1505673188136011335615656997372210053583655141376000000000:ℤ)))
    else
      (if j.val < 82 then
      (13551058693224102020540912976349890482252896272384000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow11 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (-12842119987200:ℤ)))
    else
      (if j.val < 19 then
      (-115579079884800:ℤ)
    else
      (if j.val < 20 then
      (-1040211718963200:ℤ)
    else
      (-9361905470668800:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-84257149236019200:ℤ)
    else
      (-758314343124172800:ℤ))
    else
      (if j.val < 24 then
      (-6824829088117555200:ℤ)
    else
      (if j.val < 25 then
      (-61423461793057996800:ℤ)
    else
      (-552811156137521971200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-4975300405237697740800:ℤ)
    else
      (-44777703647139279667200:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (18324449529515747573760000:ℤ))
    else
      (if j.val < 34 then
      (164920045765641728163840000:ℤ)
    else
      (if j.val < 35 then
      (1484280411890775553474560000:ℤ)
    else
      (13358523707016979981271040000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (120226713363152819831439360000:ℤ)
    else
      (if j.val < 38 then
      (1082040420268375378482954240000:ℤ)
    else
      (9738363782415378406346588160000:ℤ)))
    else
      (if j.val < 40 then
      (87645274041738405657119293440000:ℤ)
    else
      (if j.val < 41 then
      (788807466375645650914073640960000:ℤ)
    else
      (7099267197380810858226662768640000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (63893404776427297724039964917760000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-235324779557431818254133202255872000000:ℤ)
    else
      (-2117923016016886364287198820302848000000:ℤ))
    else
      (if j.val < 50 then
      (-19061307144151977278584789382725632000000:ℤ)
    else
      (if j.val < 51 then
      (-171551764297367795507263104444530688000000:ℤ)
    else
      (-1543965878676310159565367940000776192000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-13895692908086791436088311460006985728000000:ℤ)
    else
      (-125061236172781122924794803140062871552000000:ℤ))
    else
      (if j.val < 55 then
      (-1125551125555030106323153228260565843968000000:ℤ)
    else
      (if j.val < 56 then
      (-10129960129995270956908379054345092595712000000:ℤ)
    else
      (-91169641169957438612175411489105833361408000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (335785450559769902611404645077919326640537600000000:ℤ)
    else
      (if j.val < 62 then
      (3022069055037929123502641805701273939764838400000000:ℤ)
    else
      (27198621495341362111523776251311465457883545600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (244787593458072259003713986261803189120951910400000000:ℤ)
    else
      (2203088341122650331033425876356228702088567193600000000:ℤ))
    else
      (if j.val < 66 then
      (19827795070103852979300832887206058318797104742400000000:ℤ)
    else
      (if j.val < 67 then
      (178450155630934676813707495984854524869173942681600000000:ℤ)
    else
      (1606051400678412091323367463863690723822565484134400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (14454462606105708821910307174773216514403089357209600000000:ℤ)
    else
      (130090163454951379397192764572958948629627804214886400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-4312197046044578494558917067222069886039613342713118720000000000:ℤ)
    else
      (-38809773414401206451030253604998628974356520084418068480000000000:ℤ))
    else
      (if j.val < 76 then
      (-349287960729610858059272282444987660769208680759762616320000000000:ℤ)
    else
      (if j.val < 77 then
      (-3143591646566497722533450542004888946922878126837863546880000000000:ℤ)
    else
      (-28292324819098479502801054878044000522305903141540771921920000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-254630923371886315525209493902396004700753128273866947297280000000000:ℤ)
    else
      (if j.val < 80 then
      (-2291678310346976839726885445121564042306778154464802525675520000000000:ℤ)
    else
      (-20625104793122791557541969006094076380761003390183222731079680000000000:ℤ)))
    else
      (if j.val < 82 then
      (-185625943138105124017877721054846687426849030511649004579717120000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow12 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (36:ℤ)
    else
      (324:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (2916:ℤ)
    else
      (if j.val < 17 then
      (26244:ℤ)
    else
      (3210529996800:ℤ)))
    else
      (if j.val < 19 then
      (28894769971200:ℤ)
    else
      (if j.val < 20 then
      (260052929740800:ℤ)
    else
      (2340476367667200:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (21064287309004800:ℤ)
    else
      (189578585781043200:ℤ))
    else
      (if j.val < 24 then
      (1706207272029388800:ℤ)
    else
      (if j.val < 25 then
      (15355865448264499200:ℤ)
    else
      (138202789034380492800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1243825101309424435200:ℤ)
    else
      (11194425911784819916800:ℤ))
    else
      (if j.val < 29 then
      (12842119987200:ℤ)
    else
      (if j.val < 30 then
      (115579079884800:ℤ)
    else
      (1040211718963200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (9361905470668800:ℤ)
    else
      (1145278095594734223360000:ℤ))
    else
      (if j.val < 34 then
      (10307502860352608010240000:ℤ)
    else
      (if j.val < 35 then
      (92767525743173472092160000:ℤ)
    else
      (834907731688561248829440000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (7514169585197051239464960000:ℤ)
    else
      (if j.val < 38 then
      (67627526266773461155184640000:ℤ)
    else
      (608647736400961150396661760000:ℤ)))
    else
      (if j.val < 40 then
      (5477829627608650353569955840000:ℤ)
    else
      (if j.val < 41 then
      (49300466648477853182129602560000:ℤ)
    else
      (443704199836300678639166423040000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (3993337798526706107752497807360000:ℤ)
    else
      (4581112382378936893440000:ℤ))
    else
      (if j.val < 45 then
      (41230011441410432040960000:ℤ)
    else
      (if j.val < 46 then
      (371070102972693888368640000:ℤ)
    else
      (3339630926754244995317760000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (3676949680584872160220831285248000000:ℤ)
    else
      (33092547125263849441987481567232000000:ℤ))
    else
      (if j.val < 50 then
      (297832924127374644977887334105088000000:ℤ)
    else
      (if j.val < 51 then
      (2680496317146371804800986006945792000000:ℤ)
    else
      (24124466854317346243208874062512128000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (217120201688856116188879866562609152000000:ℤ)
    else
      (1954081815199705045699918799063482368000000:ℤ))
    else
      (if j.val < 55 then
      (17586736336797345411299269191571341312000000:ℤ)
    else
      (if j.val < 56 then
      (158280627031176108701693422724142071808000000:ℤ)
    else
      (1424525643280584978315240804517278646272000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (14707798722339488640883325140992000000:ℤ)
    else
      (if j.val < 59 then
      (132370188501055397767949926268928000000:ℤ)
    else
      (1191331696509498579911549336420352000000:ℤ)))
    else
      (if j.val < 61 then
      (1311661916249101182075799394835622369689600000000:ℤ)
    else
      (if j.val < 62 then
      (11804957246241910638682194553520601327206400000000:ℤ)
    else
      (106244615216177195748139750981685411944857600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (956201536945594761733257758835168707503718400000000:ℤ)
    else
      (8605813832510352855599319829516518367533465600000000:ℤ))
    else
      (if j.val < 66 then
      (77452324492593175700393878465648665307801190400000000:ℤ)
    else
      (if j.val < 67 then
      (697070920433338581303544906190837987770210713600000000:ℤ)
    else
      (6273638283900047231731904155717541889931896422400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (56462744555100425085587137401457877009387067801600000000:ℤ)
    else
      (508164700995903825770284236613120893084483610214400000000:ℤ))
    else
      (if j.val < 71 then
      (5246647664996404728303197579342489478758400000000:ℤ)
    else
      (if j.val < 72 then
      (47219828984967642554728778214082405308825600000000:ℤ)
    else
      (424978460864708782992559003926741647779430400000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (4211129927777908686092692448459052623085559904993280000000000:ℤ)
    else
      (37900169350001178174834232036131473607770039144939520000000000:ℤ))
    else
      (if j.val < 76 then
      (341101524150010603573508088325183262469930352304455680000000000:ℤ)
    else
      (if j.val < 77 then
      (3069913717350095432161572794926649362229373170740101120000000000:ℤ)
    else
      (27629223456150858889454155154339844260064358536660910080000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (248663011105357730005087396389058598340579226829948190720000000000:ℤ)
    else
      (if j.val < 80 then
      (2237967099948219570045786567501527385065213041469533716480000000000:ℤ)
    else
      (20141703899533976130412079107513746465586917373225803448320000000000:ℤ)))
    else
      (if j.val < 82 then
      (181275335095805785173708711967623718190282256359032231034880000000000:ℤ)
    else
      (if j.val < 83 then
      (16844519711111634744370769793836210492342239619973120000000000:ℤ)
    else
      (151600677400004712699336928144525894431080156579758080000000000:ℤ))))))))
def rowRow13 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (3:ℤ)))
    else
      (if j.val < 19 then
      (27:ℤ)
    else
      (if j.val < 20 then
      (243:ℤ)
    else
      (2187:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (19683:ℤ)
    else
      (177147:ℤ))
    else
      (if j.val < 24 then
      (1594323:ℤ)
    else
      (if j.val < 25 then
      (14348907:ℤ)
    else
      (129140163:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1162261467:ℤ)
    else
      (10460353203:ℤ))
    else
      (if j.val < 29 then
      (12:ℤ)
    else
      (if j.val < 30 then
      (108:ℤ)
    else
      (972:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (8748:ℤ)
    else
      (2140353331200:ℤ))
    else
      (if j.val < 34 then
      (19263179980800:ℤ)
    else
      (if j.val < 35 then
      (173368619827200:ℤ)
    else
      (1560317578444800:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (14042858206003200:ℤ)
    else
      (if j.val < 38 then
      (126385723854028800:ℤ)
    else
      (1137471514686259200:ℤ)))
    else
      (if j.val < 40 then
      (10237243632176332800:ℤ)
    else
      (if j.val < 41 then
      (92135192689586995200:ℤ)
    else
      (829216734206282956800:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (7462950607856546611200:ℤ)
    else
      (8561413324800:ℤ))
    else
      (if j.val < 45 then
      (77052719923200:ℤ)
    else
      (if j.val < 46 then
      (693474479308800:ℤ)
    else
      (6241270313779200:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (10307502860352608010240000:ℤ)
    else
      (92767525743173472092160000:ℤ))
    else
      (if j.val < 50 then
      (834907731688561248829440000:ℤ)
    else
      (if j.val < 51 then
      (7514169585197051239464960000:ℤ)
    else
      (67627526266773461155184640000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (608647736400961150396661760000:ℤ)
    else
      (5477829627608650353569955840000:ℤ))
    else
      (if j.val < 55 then
      (49300466648477853182129602560000:ℤ)
    else
      (if j.val < 56 then
      (443704199836300678639166423040000:ℤ)
    else
      (3993337798526706107752497807360000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (41230011441410432040960000:ℤ)
    else
      (if j.val < 59 then
      (371070102972693888368640000:ℤ)
    else
      (3339630926754244995317760000:ℤ)))
    else
      (if j.val < 61 then
      (4902599574113162880294441713664000000:ℤ)
    else
      (if j.val < 62 then
      (44123396167018465922649975422976000000:ℤ)
    else
      (397110565503166193303849778806784000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (3573995089528495739734648009261056000000:ℤ)
    else
      (32165955805756461657611832083349504000000:ℤ))
    else
      (if j.val < 66 then
      (289493602251808154918506488750145536000000:ℤ)
    else
      (if j.val < 67 then
      (2605442420266273394266558398751309824000000:ℤ)
    else
      (23448981782396460548399025588761788416000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (211040836041568144935591230298856095744000000:ℤ)
    else
      (1899367524374113304420321072689704861696000000:ℤ))
    else
      (if j.val < 71 then
      (19610398296452651521177766854656000000:ℤ)
    else
      (if j.val < 72 then
      (176493584668073863690599901691904000000:ℤ)
    else
      (1588442262012664773215399115227136000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (19674928743736517731136990922534335545344000000000:ℤ)
    else
      (177074358693628659580232918302809019908096000000000:ℤ))
    else
      (if j.val < 76 then
      (1593669228242657936222096264725281179172864000000000:ℤ)
    else
      (if j.val < 77 then
      (14343023054183921425998866382527530612555776000000000:ℤ)
    else
      (129087207487655292833989797442747775513001984000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (1161784867388897635505908176984729979617017856000000000:ℤ)
    else
      (if j.val < 80 then
      (10456063806500078719553173592862569816553160704000000000:ℤ)
    else
      (94104574258500708475978562335763128348978446336000000000:ℤ)))
    else
      (if j.val < 82 then
      (846941168326506376283807061021868155140806017024000000000:ℤ)
    else
      (if j.val < 83 then
      (78699714974946070924547963690137342181376000000000:ℤ)
    else
      (708297434774514638320931673211236079632384000000000:ℤ))))))))
def rowRow14 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 3 then
      (81:ℤ)
    else
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))
    else
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (if j.val < 9 then
      (43046721:ℤ)
    else
      (387420489:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (3486784401:ℤ)
    else
      (31381059609:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (36:ℤ)
    else
      (324:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (2916:ℤ)
    else
      (if j.val < 17 then
      (26244:ℤ)
    else
      (6421059993600:ℤ)))
    else
      (if j.val < 19 then
      (57789539942400:ℤ)
    else
      (if j.val < 20 then
      (520105859481600:ℤ)
    else
      (4680952735334400:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (42128574618009600:ℤ)
    else
      (379157171562086400:ℤ))
    else
      (if j.val < 24 then
      (3412414544058777600:ℤ)
    else
      (if j.val < 25 then
      (30711730896528998400:ℤ)
    else
      (276405578068760985600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2487650202618848870400:ℤ)
    else
      (22388851823569639833600:ℤ))
    else
      (if j.val < 29 then
      (25684239974400:ℤ)
    else
      (if j.val < 30 then
      (231158159769600:ℤ)
    else
      (2080423437926400:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (18723810941337600:ℤ)
    else
      (4581112382378936893440000:ℤ))
    else
      (if j.val < 34 then
      (41230011441410432040960000:ℤ)
    else
      (if j.val < 35 then
      (371070102972693888368640000:ℤ)
    else
      (3339630926754244995317760000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (30056678340788204957859840000:ℤ)
    else
      (if j.val < 38 then
      (270510105067093844620738560000:ℤ)
    else
      (2434590945603844601586647040000:ℤ)))
    else
      (if j.val < 40 then
      (21911318510434601414279823360000:ℤ)
    else
      (if j.val < 41 then
      (197201866593911412728518410240000:ℤ)
    else
      (1774816799345202714556665692160000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (15973351194106824431009991229440000:ℤ)
    else
      (18324449529515747573760000:ℤ))
    else
      (if j.val < 45 then
      (164920045765641728163840000:ℤ)
    else
      (if j.val < 46 then
      (1484280411890775553474560000:ℤ)
    else
      (13358523707016979981271040000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (29415597444678977281766650281984000000:ℤ)
    else
      (264740377002110795535899852537856000000:ℤ))
    else
      (if j.val < 50 then
      (2382663393018997159823098672840704000000:ℤ)
    else
      (if j.val < 51 then
      (21443970537170974438407888055566336000000:ℤ)
    else
      (192995734834538769945670992500097024000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1736961613510848929511038932500873216000000:ℤ)
    else
      (15632654521597640365599350392507858944000000:ℤ))
    else
      (if j.val < 55 then
      (140693890694378763290394153532570730496000000:ℤ)
    else
      (if j.val < 56 then
      (1266245016249408869613547381793136574464000000:ℤ)
    else
      (11396205146244679826521926436138229170176000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (117662389778715909127066601127936000000:ℤ)
    else
      (if j.val < 59 then
      (1058961508008443182143599410151424000000:ℤ)
    else
      (9530653572075988639292394691362816000000:ℤ)))
    else
      (if j.val < 61 then
      (20986590659985618913212790317369957915033600000000:ℤ)
    else
      (if j.val < 62 then
      (188879315939870570218915112856329621235302400000000:ℤ)
    else
      (1699913843458835131970236015706966591117721600000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (15299224591129516187732124141362699320059494400000000:ℤ)
    else
      (137693021320165645689589117272264293880535449600000000:ℤ))
    else
      (if j.val < 66 then
      (1239237191881490811206302055450378644924819046400000000:ℤ)
    else
      (if j.val < 67 then
      (11153134726933417300856718499053407804323371417600000000:ℤ)
    else
      (100378212542400755707710466491480670238910342758400000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (903403912881606801369394198423326032150193084825600000000:ℤ)
    else
      (8130635215934461212324547785809934289351737763430400000000:ℤ))
    else
      (if j.val < 71 then
      (83946362639942475652851161269479831660134400000000:ℤ)
    else
      (if j.val < 72 then
      (755517263759482280875660451425318484941209600000000:ℤ)
    else
      (6799655373835340527880944062827866364470886400000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (134756157688893077954966158350689683938737916959784960000000000:ℤ)
    else
      (1212805419200037701594695425156207155448641252638064640000000000:ℤ))
    else
      (if j.val < 76 then
      (10915248772800339314352258826405864399037771273742581760000000000:ℤ)
    else
      (if j.val < 77 then
      (98237238955203053829170329437652779591339941463683235840000000000:ℤ)
    else
      (884135150596827484462532964938875016322059473173149122560000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (7957216355371447360162796684449875146898535258558342103040000000000:ℤ)
    else
      (if j.val < 80 then
      (71614947198343026241465170160048876322086817327025078927360000000000:ℤ)
    else
      (644534524785087236173186531440439886898781355943225710346240000000000:ℤ)))
    else
      (if j.val < 82 then
      (5800810723065785125558678782963958982089032203489031393116160000000000:ℤ)
    else
      (if j.val < 83 then
      (539024630755572311819864633402758735754951667839139840000000000:ℤ)
    else
      (4851221676800150806378781700624828621794565010552258560000000000:ℤ))))))))
def rowRow15 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (36:ℤ)
    else
      (324:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (2916:ℤ)
    else
      (if j.val < 17 then
      (26244:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (12842119987200:ℤ)
    else
      (if j.val < 30 then
      (115579079884800:ℤ)
    else
      (1040211718963200:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (9361905470668800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (4581112382378936893440000:ℤ))
    else
      (if j.val < 45 then
      (41230011441410432040960000:ℤ)
    else
      (if j.val < 46 then
      (371070102972693888368640000:ℤ)
    else
      (3339630926754244995317760000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (14707798722339488640883325140992000000:ℤ)
    else
      (if j.val < 59 then
      (132370188501055397767949926268928000000:ℤ)
    else
      (1191331696509498579911549336420352000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (5246647664996404728303197579342489478758400000000:ℤ)
    else
      (if j.val < 72 then
      (47219828984967642554728778214082405308825600000000:ℤ)
    else
      (424978460864708782992559003926741647779430400000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (0:ℤ)
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (16844519711111634744370769793836210492342239619973120000000000:ℤ)
    else
      (151600677400004712699336928144525894431080156579758080000000000:ℤ))))))))
def rowRow16 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 3 then
      (108:ℤ)
    else
      (if j.val < 4 then
      (1458:ℤ)
    else
      (17496:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (196830:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (if j.val < 9 then
      (229582512:ℤ)
    else
      (2324522934:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (23245229340:ℤ)
    else
      (230127770466:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (-2140353331200:ℤ)))
    else
      (if j.val < 19 then
      (-57789539942400:ℤ)
    else
      (if j.val < 20 then
      (-866843099136000:ℤ)
    else
      (-10922223049113600:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-126385723854028800:ℤ)
    else
      (-1390242962394316800:ℤ))
    else
      (if j.val < 24 then
      (-14787129690921369600:ℤ)
    else
      (if j.val < 25 then
      (-153558654482644992000:ℤ)
    else
      (-1566298275722978918400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-15755117949919376179200:ℤ)
    else
      (-156721962764987478835200:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (27486674294273621360640000:ℤ)
    else
      (if j.val < 35 then
      (494760137296925184491520000:ℤ)
    else
      (6679261853508489990635520000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (80151142242101879887626240000:ℤ)
    else
      (if j.val < 38 then
      (901700350223646148735795200000:ℤ)
    else
      (9738363782415378406346588160000:ℤ)))
    else
      (if j.val < 40 then
      (102252819715361473266639175680000:ℤ)
    else
      (if j.val < 41 then
      (1051743288500860867885431521280000:ℤ)
    else
      (10648900796071216287339994152960000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (106489007960712162873399941529600000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-9805199148226325760588883427328000000:ℤ)
    else
      (-264740377002110795535899852537856000000:ℤ))
    else
      (if j.val < 50 then
      (-3971105655031661933038497788067840000000:ℤ)
    else
      (if j.val < 51 then
      (-50035931253398940356285072129654784000000:ℤ)
    else
      (-578987204503616309837012977500291072000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-6368859249539779408207142752503201792000000:ℤ)
    else
      (-67741502926923108250930518367534055424000000:ℤ))
    else
      (if j.val < 55 then
      (-703469453471893816451970767662853652480000000:ℤ)
    else
      (if j.val < 56 then
      (-7175388425413316927810101830161107255296000000:ℤ)
    else
      (-72175965926216305567972200762208784744448000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (125919543959913713479276741904219747490201600000000:ℤ)
    else
      (2266551791278446842626981354275955454823628800000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (30598449182259032375464248282725398640118988800000000:ℤ)
    else
      (367181390187108388505570979392704783681427865600000000:ℤ))
    else
      (if j.val < 66 then
      (4130790639604969370687673518167928816416063488000000000:ℤ)
    else
      (if j.val < 67 then
      (44612538907733669203426873996213631217293485670400000000:ℤ)
    else
      (468431658531203526635982176960243127781581599539200000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (4818154202035236273970102391591072171467696452403200000000:ℤ)
    else
      (48783811295606767273947286714859605736110426580582400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-44918719229631025984988719450229894646245972319928320000000000:ℤ)
    else
      (-1212805419200037701594695425156207155448641252638064640000000000:ℤ))
    else
      (if j.val < 76 then
      (-18192081288000565523920431377343107331729618789570969600000000000:ℤ)
    else
      (if j.val < 77 then
      (-229220224228807125601397435354523152379793196748594216960000000000:ℤ)
    else
      (-2652405451790482453387598894816625048966178419519447367680000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-29176459969695306987263587842982875538627962614713921044480000000000:ℤ)
    else
      (if j.val < 80 then
      (-310331437859486447046349070693545130729042875083775342018560000000000:ℤ)
    else
      (-3222672623925436180865932657202199434493906779716128551731200000000000:ℤ)))
    else
      (if j.val < 82 then
      (-32871260764039449044832513103462434231837849153104511227658240000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow17 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 3 then
      (108:ℤ)
    else
      (if j.val < 4 then
      (1458:ℤ)
    else
      (17496:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (196830:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (if j.val < 9 then
      (229582512:ℤ)
    else
      (2324522934:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (23245229340:ℤ)
    else
      (230127770466:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (24:ℤ)
    else
      (432:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (5832:ℤ)
    else
      (if j.val < 17 then
      (69984:ℤ)
    else
      (1070176665600:ℤ)))
    else
      (if j.val < 19 then
      (28894769971200:ℤ)
    else
      (if j.val < 20 then
      (433421549568000:ℤ)
    else
      (5461111524556800:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (63192861927014400:ℤ)
    else
      (695121481197158400:ℤ))
    else
      (if j.val < 24 then
      (7393564845460684800:ℤ)
    else
      (if j.val < 25 then
      (76779327241322496000:ℤ)
    else
      (783149137861489459200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (7877558974959688089600:ℤ)
    else
      (78360981382493739417600:ℤ))
    else
      (if j.val < 29 then
      (4280706662400:ℤ)
    else
      (if j.val < 30 then
      (115579079884800:ℤ)
    else
      (1733686198272000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (21844446098227200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (6871668573568405340160000:ℤ)
    else
      (if j.val < 35 then
      (123690034324231296122880000:ℤ)
    else
      (1669815463377122497658880000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (20037785560525469971906560000:ℤ)
    else
      (if j.val < 38 then
      (225425087555911537183948800000:ℤ)
    else
      (2434590945603844601586647040000:ℤ)))
    else
      (if j.val < 40 then
      (25563204928840368316659793920000:ℤ)
    else
      (if j.val < 41 then
      (262935822125215216971357880320000:ℤ)
    else
      (2662225199017804071834998538240000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (26622251990178040718349985382400000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (27486674294273621360640000:ℤ)
    else
      (if j.val < 46 then
      (494760137296925184491520000:ℤ)
    else
      (6679261853508489990635520000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (1225649893528290720073610428416000000:ℤ)
    else
      (33092547125263849441987481567232000000:ℤ))
    else
      (if j.val < 50 then
      (496388206878957741629812223508480000000:ℤ)
    else
      (if j.val < 51 then
      (6254491406674867544535634016206848000000:ℤ)
    else
      (72373400562952038729626622187536384000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (796107406192472426025892844062900224000000:ℤ)
    else
      (8467687865865388531366314795941756928000000:ℤ))
    else
      (if j.val < 55 then
      (87933681683986727056496345957856706560000000:ℤ)
    else
      (if j.val < 56 then
      (896923553176664615976262728770138406912000000:ℤ)
    else
      (9021995740777038195996525095276098093056000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (4902599574113162880294441713664000000:ℤ)
    else
      (if j.val < 59 then
      (132370188501055397767949926268928000000:ℤ)
    else
      (1985552827515830966519248894033920000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (7869971497494607092454796369013734218137600000000:ℤ)
    else
      (141659486954902927664186334642247215926476800000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (1912403073891189523466515517670337415007436800000000:ℤ)
    else
      (22948836886694274281598186212044048980089241600000000:ℤ))
    else
      (if j.val < 66 then
      (258174414975310585667979594885495551026003968000000000:ℤ)
    else
      (if j.val < 67 then
      (2788283681733354325214179624763351951080842854400000000:ℤ)
    else
      (29276978658200220414748886060015195486348849971200000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (301134637627202267123131399474442010716731028275200000000:ℤ)
    else
      (3048988205975422954621705419678725358506901661286400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (31479885989978428369819185476054936872550400000000:ℤ)
    else
      (566637947819611710656745338568988863705907200000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (1403709975925969562030897482819684207695186634997760000000000:ℤ)
    else
      (37900169350001178174834232036131473607770039144939520000000000:ℤ))
    else
      (if j.val < 76 then
      (568502540250017672622513480541972104116550587174092800000000000:ℤ)
    else
      (if j.val < 77 then
      (7163132007150222675043669854828848511868537398393569280000000000:ℤ)
    else
      (82887670368452576668362465463019532780193075609982730240000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (911764374052978343351987120093214860582123831709810032640000000000:ℤ)
    else
      (if j.val < 80 then
      (9697857433108951470198408459173285335282589846367979438080000000000:ℤ)
    else
      (100708519497669880652060395537568732327934586866129017241600000000000:ℤ)))
    else
      (if j.val < 82 then
      (1027226898876232782651016034483201069744932786034515975864320000000000:ℤ)
    else
      (if j.val < 83 then
      (5614839903703878248123589931278736830780746539991040000000000:ℤ)
    else
      (151600677400004712699336928144525894431080156579758080000000000:ℤ))))))))
def rowRow18 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (17836277760000:ℤ)))
    else
      (if j.val < 19 then
      (445906944000000:ℤ)
    else
      (if j.val < 20 then
      (11147673600000000:ℤ)
    else
      (278691840000000000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (6967296000000000000:ℤ)
    else
      (174182400000000000000:ℤ))
    else
      (if j.val < 24 then
      (4354560000000000000000:ℤ)
    else
      (if j.val < 25 then
      (108864000000000000000000:ℤ)
    else
      (2721600000000000000000000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (68040000000000000000000000:ℤ)
    else
      (1701000000000000000000000000:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (12725312173274824704000000:ℤ))
    else
      (if j.val < 34 then
      (318132804331870617600000000:ℤ)
    else
      (if j.val < 35 then
      (7953320108296765440000000000:ℤ)
    else
      (198833002707419136000000000000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (4970825067685478400000000000000:ℤ)
    else
      (if j.val < 38 then
      (124270626692136960000000000000000:ℤ)
    else
      (3106765667303424000000000000000000:ℤ)))
    else
      (if j.val < 40 then
      (77669141682585600000000000000000000:ℤ)
    else
      (if j.val < 41 then
      (1941728542064640000000000000000000000:ℤ)
    else
      (48543213551616000000000000000000000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (1213580338790400000000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (226972202505239022235853783040000000000:ℤ)
    else
      (5674305062630975555896344576000000000000:ℤ))
    else
      (if j.val < 50 then
      (141857626565774388897408614400000000000000:ℤ)
    else
      (if j.val < 51 then
      (3546440664144359722435215360000000000000000:ℤ)
    else
      (88661016603608993060880384000000000000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2216525415090224826522009600000000000000000000:ℤ)
    else
      (55413135377255620663050240000000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (1385328384431390516576256000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (34633209610784762914406400000000000000000000000000:ℤ)
    else
      (865830240269619072860160000000000000000000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (161933569907296442231580172201928687616000000000000:ℤ)
    else
      (if j.val < 62 then
      (4048339247682411055789504305048217190400000000000000:ℤ)
    else
      (101208481192060276394737607626205429760000000000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (2530212029801506909868440190655135744000000000000000000:ℤ)
    else
      (63255300745037672746711004766378393600000000000000000000:ℤ))
    else
      (if j.val < 66 then
      (1581382518625941818667775119159459840000000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (39534562965648545466694377978986496000000000000000000000000:ℤ)
    else
      (988364074141213636667359449474662400000000000000000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (24709101853530340916683986236866560000000000000000000000000000:ℤ)
    else
      (617727546338258522917099655921664000000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (2888292131534916794302258195102230880031248220160000000000000000:ℤ)
    else
      (72207303288372919857556454877555772000781205504000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (1805182582209322996438911371938894300019530137600000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (45129564555233074910972784298472357500488253440000000000000000000000:ℤ)
    else
      (1128239113880826872774319607461808937512206336000000000000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (28205977847020671819357990186545223437805158400000000000000000000000000:ℤ)
    else
      (if j.val < 80 then
      (705149446175516795483949754663630585945128960000000000000000000000000000:ℤ)
    else
      (17628736154387919887098743866590764648628224000000000000000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (440718403859697997177468596664769116215705600000000000000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow19 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (5:ℤ)))
    else
      (if j.val < 19 then
      (125:ℤ)
    else
      (if j.val < 20 then
      (3125:ℤ)
    else
      (78125:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (1953125:ℤ)
    else
      (48828125:ℤ))
    else
      (if j.val < 24 then
      (1220703125:ℤ)
    else
      (if j.val < 25 then
      (30517578125:ℤ)
    else
      (762939453125:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (19073486328125:ℤ)
    else
      (476837158203125:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (7134511104000:ℤ))
    else
      (if j.val < 34 then
      (178362777600000:ℤ)
    else
      (if j.val < 35 then
      (4459069440000000:ℤ)
    else
      (111476736000000000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (2786918400000000000:ℤ)
    else
      (if j.val < 38 then
      (69672960000000000000:ℤ)
    else
      (1741824000000000000000:ℤ)))
    else
      (if j.val < 40 then
      (43545600000000000000000:ℤ)
    else
      (if j.val < 41 then
      (1088640000000000000000000:ℤ)
    else
      (27216000000000000000000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (680400000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (190879682599122370560000000:ℤ)
    else
      (4771992064978059264000000000:ℤ))
    else
      (if j.val < 50 then
      (119299801624451481600000000000:ℤ)
    else
      (if j.val < 51 then
      (2982495040611287040000000000000:ℤ)
    else
      (74562376015282176000000000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1864059400382054400000000000000000:ℤ)
    else
      (46601485009551360000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (1165037125238784000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (29125928130969600000000000000000000000:ℤ)
    else
      (728148203274240000000000000000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (181577762004191217788683026432000000000:ℤ)
    else
      (if j.val < 62 then
      (4539444050104780444717075660800000000000:ℤ)
    else
      (113486101252619511117926891520000000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (2837152531315487777948172288000000000000000:ℤ)
    else
      (70928813282887194448704307200000000000000000:ℤ))
    else
      (if j.val < 66 then
      (1773220332072179861217607680000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (44330508301804496530440192000000000000000000000:ℤ)
    else
      (1108262707545112413261004800000000000000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (27706567688627810331525120000000000000000000000000:ℤ)
    else
      (692664192215695258288128000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (4048339247682411055789504305048217190400000000000000:ℤ)
    else
      (101208481192060276394737607626205429760000000000000000:ℤ))
    else
      (if j.val < 76 then
      (2530212029801506909868440190655135744000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (63255300745037672746711004766378393600000000000000000000:ℤ)
    else
      (1581382518625941818667775119159459840000000000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (39534562965648545466694377978986496000000000000000000000000:ℤ)
    else
      (if j.val < 80 then
      (988364074141213636667359449474662400000000000000000000000000:ℤ)
    else
      (24709101853530340916683986236866560000000000000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (617727546338258522917099655921664000000000000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow20 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (35672555520000:ℤ)))
    else
      (if j.val < 19 then
      (891813888000000:ℤ)
    else
      (if j.val < 20 then
      (22295347200000000:ℤ)
    else
      (557383680000000000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (13934592000000000000:ℤ)
    else
      (348364800000000000000:ℤ))
    else
      (if j.val < 24 then
      (8709120000000000000000:ℤ)
    else
      (if j.val < 25 then
      (217728000000000000000000:ℤ)
    else
      (5443200000000000000000000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (136080000000000000000000000:ℤ)
    else
      (3402000000000000000000000000:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (50901248693099298816000000:ℤ))
    else
      (if j.val < 34 then
      (1272531217327482470400000000:ℤ)
    else
      (if j.val < 35 then
      (31813280433187061760000000000:ℤ)
    else
      (795332010829676544000000000000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (19883300270741913600000000000000:ℤ)
    else
      (if j.val < 38 then
      (497082506768547840000000000000000:ℤ)
    else
      (12427062669213696000000000000000000:ℤ)))
    else
      (if j.val < 40 then
      (310676566730342400000000000000000000:ℤ)
    else
      (if j.val < 41 then
      (7766914168258560000000000000000000000:ℤ)
    else
      (194172854206464000000000000000000000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (4854321355161600000000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (1815777620041912177886830264320000000000:ℤ)
    else
      (45394440501047804447170756608000000000000:ℤ))
    else
      (if j.val < 50 then
      (1134861012526195111179268915200000000000000:ℤ)
    else
      (if j.val < 51 then
      (28371525313154877779481722880000000000000000:ℤ)
    else
      (709288132828871944487043072000000000000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (17732203320721798612176076800000000000000000000:ℤ)
    else
      (443305083018044965304401920000000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (11082627075451124132610048000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (277065676886278103315251200000000000000000000000000:ℤ)
    else
      (6926641922156952582881280000000000000000000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 61 then
      (2590937118516743075705282755230859001856000000000000:ℤ)
    else
      (if j.val < 62 then
      (64773427962918576892632068880771475046400000000000000:ℤ)
    else
      (1619335699072964422315801722019286876160000000000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (40483392476824110557895043050482171904000000000000000000:ℤ)
    else
      (1012084811920602763947376076262054297600000000000000000000:ℤ))
    else
      (if j.val < 66 then
      (25302120298015069098684401906551357440000000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (632553007450376727467110047663783936000000000000000000000000:ℤ)
    else
      (15813825186259418186677751191594598400000000000000000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (395345629656485454666943779789864960000000000000000000000000000:ℤ)
    else
      (9883640741412136366673594494746624000000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (92425348209117337417672262243271388160999943045120000000000000000:ℤ)
    else
      (2310633705227933435441806556081784704024998576128000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (57765842630698335886045163902044617600624964403200000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (1444146065767458397151129097551115440015624110080000000000000000000000:ℤ)
    else
      (36103651644186459928778227438777886000390602752000000000000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (902591291104661498219455685969447150009765068800000000000000000000000000:ℤ)
    else
      (if j.val < 80 then
      (22564782277616537455486392149236178750244126720000000000000000000000000000:ℤ)
    else
      (564119556940413436387159803730904468756103168000000000000000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (14102988923510335909678995093272611718902579200000000000000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (0:ℤ)
    else
      (0:ℤ))))))))
def rowRow21 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (100:ℤ)
    else
      (2500:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (62500:ℤ)
    else
      (if j.val < 17 then
      (1562500:ℤ)
    else
      (-8918138880000:ℤ)))
    else
      (if j.val < 19 then
      (-222953472000000:ℤ)
    else
      (if j.val < 20 then
      (-5573836800000000:ℤ)
    else
      (-139345920000000000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-3483648000000000000:ℤ)
    else
      (-87091200000000000000:ℤ))
    else
      (if j.val < 24 then
      (-2177280000000000000000:ℤ)
    else
      (if j.val < 25 then
      (-54432000000000000000000:ℤ)
    else
      (-1360800000000000000000000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-34020000000000000000000000:ℤ)
    else
      (-850500000000000000000000000:ℤ))
    else
      (if j.val < 29 then
      (-35672555520000:ℤ)
    else
      (if j.val < 30 then
      (-891813888000000:ℤ)
    else
      (-22295347200000000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-557383680000000000:ℤ)
    else
      (3181328043318706176000000:ℤ))
    else
      (if j.val < 34 then
      (79533201082967654400000000:ℤ)
    else
      (if j.val < 35 then
      (1988330027074191360000000000:ℤ)
    else
      (49708250676854784000000000000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (1242706266921369600000000000000:ℤ)
    else
      (if j.val < 38 then
      (31067656673034240000000000000000:ℤ)
    else
      (776691416825856000000000000000000:ℤ)))
    else
      (if j.val < 40 then
      (19417285420646400000000000000000000:ℤ)
    else
      (if j.val < 41 then
      (485432135516160000000000000000000000:ℤ)
    else
      (12135803387904000000000000000000000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (303395084697600000000000000000000000000:ℤ)
    else
      (12725312173274824704000000:ℤ))
    else
      (if j.val < 45 then
      (318132804331870617600000000:ℤ)
    else
      (if j.val < 46 then
      (7953320108296765440000000000:ℤ)
    else
      (198833002707419136000000000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-28371525313154877779481722880000000000:ℤ)
    else
      (-709288132828871944487043072000000000000:ℤ))
    else
      (if j.val < 50 then
      (-17732203320721798612176076800000000000000:ℤ)
    else
      (if j.val < 51 then
      (-443305083018044965304401920000000000000000:ℤ)
    else
      (-11082627075451124132610048000000000000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-277065676886278103315251200000000000000000000:ℤ)
    else
      (-6926641922156952582881280000000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (-173166048053923814572032000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (-4329151201348095364300800000000000000000000000000:ℤ)
    else
      (-108228780033702384107520000000000000000000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-113486101252619511117926891520000000000:ℤ)
    else
      (if j.val < 59 then
      (-2837152531315487777948172288000000000000:ℤ)
    else
      (-70928813282887194448704307200000000000000:ℤ)))
    else
      (if j.val < 61 then
      (10120848119206027639473760762620542976000000000000:ℤ)
    else
      (if j.val < 62 then
      (253021202980150690986844019065513574400000000000000:ℤ)
    else
      (6325530074503767274671100476637839360000000000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (158138251862594181866777511915945984000000000000000000:ℤ)
    else
      (3953456296564854546669437797898649600000000000000000000:ℤ))
    else
      (if j.val < 66 then
      (98836407414121363666735944947466240000000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (2470910185353034091668398623686656000000000000000000000000:ℤ)
    else
      (61772754633825852291709965592166400000000000000000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (1544318865845646307292749139804160000000000000000000000000000:ℤ)
    else
      (38607971646141157682318728495104000000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (40483392476824110557895043050482171904000000000000:ℤ)
    else
      (if j.val < 72 then
      (1012084811920602763947376076262054297600000000000000:ℤ)
    else
      (25302120298015069098684401906551357440000000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-90259129110466149821945568596944715000976506880000000000000000:ℤ)
    else
      (-2256478227761653745548639214923617875024412672000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (-56411955694041343638715980373090446875610316800000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-1410298892351033590967899509327261171890257920000000000000000000000:ℤ)
    else
      (-35257472308775839774197487733181529297256448000000000000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-881436807719395994354937193329538232431411200000000000000000000000000:ℤ)
    else
      (if j.val < 80 then
      (-22035920192984899858873429833238455810785280000000000000000000000000000:ℤ)
    else
      (-550898004824622496471835745830961395269632000000000000000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (-13772450120615562411795893645774034881740800000000000000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (-361036516441864599287782274387778860003906027520000000000000000:ℤ)
    else
      (-9025912911046614982194556859694471500097650688000000000000000000:ℤ))))))))
def rowRow22 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (5:ℤ)))
    else
      (if j.val < 19 then
      (125:ℤ)
    else
      (if j.val < 20 then
      (3125:ℤ)
    else
      (78125:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (1953125:ℤ)
    else
      (48828125:ℤ))
    else
      (if j.val < 24 then
      (1220703125:ℤ)
    else
      (if j.val < 25 then
      (30517578125:ℤ)
    else
      (762939453125:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (19073486328125:ℤ)
    else
      (476837158203125:ℤ))
    else
      (if j.val < 29 then
      (20:ℤ)
    else
      (if j.val < 30 then
      (500:ℤ)
    else
      (12500:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (312500:ℤ)
    else
      (-3567255552000:ℤ))
    else
      (if j.val < 34 then
      (-89181388800000:ℤ)
    else
      (if j.val < 35 then
      (-2229534720000000:ℤ)
    else
      (-55738368000000000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (-1393459200000000000:ℤ)
    else
      (if j.val < 38 then
      (-34836480000000000000:ℤ)
    else
      (-870912000000000000000:ℤ)))
    else
      (if j.val < 40 then
      (-21772800000000000000000:ℤ)
    else
      (if j.val < 41 then
      (-544320000000000000000000:ℤ)
    else
      (-13608000000000000000000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (-340200000000000000000000000:ℤ)
    else
      (-14269022208000:ℤ))
    else
      (if j.val < 45 then
      (-356725555200000:ℤ)
    else
      (if j.val < 46 then
      (-8918138880000000:ℤ)
    else
      (-222953472000000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (47719920649780592640000000:ℤ)
    else
      (1192998016244514816000000000:ℤ))
    else
      (if j.val < 50 then
      (29824950406112870400000000000:ℤ)
    else
      (if j.val < 51 then
      (745623760152821760000000000000:ℤ)
    else
      (18640594003820544000000000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (466014850095513600000000000000000:ℤ)
    else
      (11650371252387840000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (291259281309696000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (7281482032742400000000000000000000000:ℤ)
    else
      (182037050818560000000000000000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (190879682599122370560000000:ℤ)
    else
      (if j.val < 59 then
      (4771992064978059264000000000:ℤ)
    else
      (119299801624451481600000000000:ℤ)))
    else
      (if j.val < 61 then
      (-22697220250523902223585378304000000000:ℤ)
    else
      (if j.val < 62 then
      (-567430506263097555589634457600000000000:ℤ)
    else
      (-14185762656577438889740861440000000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (-354644066414435972243521536000000000000000:ℤ)
    else
      (-8866101660360899306088038400000000000000000:ℤ))
    else
      (if j.val < 66 then
      (-221652541509022482652200960000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (-5541313537725562066305024000000000000000000000:ℤ)
    else
      (-138532838443139051657625600000000000000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (-3463320961078476291440640000000000000000000000000:ℤ)
    else
      (-86583024026961907286016000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (-90788881002095608894341513216000000000:ℤ)
    else
      (if j.val < 72 then
      (-2269722025052390222358537830400000000000:ℤ)
    else
      (-56743050626309755558963445760000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (253021202980150690986844019065513574400000000000000:ℤ)
    else
      (6325530074503767274671100476637839360000000000000000:ℤ))
    else
      (if j.val < 76 then
      (158138251862594181866777511915945984000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (3953456296564854546669437797898649600000000000000000000:ℤ)
    else
      (98836407414121363666735944947466240000000000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (2470910185353034091668398623686656000000000000000000000000:ℤ)
    else
      (if j.val < 80 then
      (61772754633825852291709965592166400000000000000000000000000:ℤ)
    else
      (1544318865845646307292749139804160000000000000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (38607971646141157682318728495104000000000000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (1012084811920602763947376076262054297600000000000000:ℤ)
    else
      (25302120298015069098684401906551357440000000000000000:ℤ))))))))
def rowRow23 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 3 then
      (625:ℤ)
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (if j.val < 9 then
      (152587890625:ℤ)
    else
      (3814697265625:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (100:ℤ)
    else
      (2500:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (62500:ℤ)
    else
      (if j.val < 17 then
      (1562500:ℤ)
    else
      (-17836277760000:ℤ)))
    else
      (if j.val < 19 then
      (-445906944000000:ℤ)
    else
      (if j.val < 20 then
      (-11147673600000000:ℤ)
    else
      (-278691840000000000:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (-6967296000000000000:ℤ)
    else
      (-174182400000000000000:ℤ))
    else
      (if j.val < 24 then
      (-4354560000000000000000:ℤ)
    else
      (if j.val < 25 then
      (-108864000000000000000000:ℤ)
    else
      (-2721600000000000000000000:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-68040000000000000000000000:ℤ)
    else
      (-1701000000000000000000000000:ℤ))
    else
      (if j.val < 29 then
      (-71345111040000:ℤ)
    else
      (if j.val < 30 then
      (-1783627776000000:ℤ)
    else
      (-44590694400000000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-1114767360000000000:ℤ)
    else
      (12725312173274824704000000:ℤ))
    else
      (if j.val < 34 then
      (318132804331870617600000000:ℤ)
    else
      (if j.val < 35 then
      (7953320108296765440000000000:ℤ)
    else
      (198833002707419136000000000000:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (4970825067685478400000000000000:ℤ)
    else
      (if j.val < 38 then
      (124270626692136960000000000000000:ℤ)
    else
      (3106765667303424000000000000000000:ℤ)))
    else
      (if j.val < 40 then
      (77669141682585600000000000000000000:ℤ)
    else
      (if j.val < 41 then
      (1941728542064640000000000000000000000:ℤ)
    else
      (48543213551616000000000000000000000000:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (1213580338790400000000000000000000000000:ℤ)
    else
      (50901248693099298816000000:ℤ))
    else
      (if j.val < 45 then
      (1272531217327482470400000000:ℤ)
    else
      (if j.val < 46 then
      (31813280433187061760000000000:ℤ)
    else
      (795332010829676544000000000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-226972202505239022235853783040000000000:ℤ)
    else
      (-5674305062630975555896344576000000000000:ℤ))
    else
      (if j.val < 50 then
      (-141857626565774388897408614400000000000000:ℤ)
    else
      (if j.val < 51 then
      (-3546440664144359722435215360000000000000000:ℤ)
    else
      (-88661016603608993060880384000000000000000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-2216525415090224826522009600000000000000000000:ℤ)
    else
      (-55413135377255620663050240000000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (-1385328384431390516576256000000000000000000000000:ℤ)
    else
      (if j.val < 56 then
      (-34633209610784762914406400000000000000000000000000:ℤ)
    else
      (-865830240269619072860160000000000000000000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-907888810020956088943415132160000000000:ℤ)
    else
      (if j.val < 59 then
      (-22697220250523902223585378304000000000000:ℤ)
    else
      (-567430506263097555589634457600000000000000:ℤ)))
    else
      (if j.val < 61 then
      (161933569907296442231580172201928687616000000000000:ℤ)
    else
      (if j.val < 62 then
      (4048339247682411055789504305048217190400000000000000:ℤ)
    else
      (101208481192060276394737607626205429760000000000000000:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (2530212029801506909868440190655135744000000000000000000:ℤ)
    else
      (63255300745037672746711004766378393600000000000000000000:ℤ))
    else
      (if j.val < 66 then
      (1581382518625941818667775119159459840000000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (39534562965648545466694377978986496000000000000000000000000:ℤ)
    else
      (988364074141213636667359449474662400000000000000000000000000:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (24709101853530340916683986236866560000000000000000000000000000:ℤ)
    else
      (617727546338258522917099655921664000000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (647734279629185768926320688807714750464000000000000:ℤ)
    else
      (if j.val < 72 then
      (16193356990729644223158017220192868761600000000000000:ℤ)
    else
      (404833924768241105578950430504821719040000000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (-2888292131534916794302258195102230880031248220160000000000000000:ℤ)
    else
      (-72207303288372919857556454877555772000781205504000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (-1805182582209322996438911371938894300019530137600000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-45129564555233074910972784298472357500488253440000000000000000000000:ℤ)
    else
      (-1128239113880826872774319607461808937512206336000000000000000000000000:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (-28205977847020671819357990186545223437805158400000000000000000000000000:ℤ)
    else
      (if j.val < 80 then
      (-705149446175516795483949754663630585945128960000000000000000000000000000:ℤ)
    else
      (-17628736154387919887098743866590764648628224000000000000000000000000000000:ℤ)))
    else
      (if j.val < 82 then
      (-440718403859697997177468596664769116215705600000000000000000000000000000000:ℤ)
    else
      (if j.val < 83 then
      (-11553168526139667177209032780408923520124992880640000000000000000:ℤ)
    else
      (-288829213153491679430225819510223088003124822016000000000000000000:ℤ))))))))
def rowRow24 (j : Fin 84) : ℤ :=
  (if j.val < 42 then
      (if j.val < 21 then
      (if j.val < 10 then
      (if j.val < 5 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 7 then
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 15 then
      (if j.val < 12 then
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (if j.val < 14 then
      (100:ℤ)
    else
      (2500:ℤ))))
    else
      (if j.val < 18 then
      (if j.val < 16 then
      (62500:ℤ)
    else
      (if j.val < 17 then
      (1562500:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 31 then
      (if j.val < 26 then
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (-35672555520000:ℤ)
    else
      (if j.val < 30 then
      (-891813888000000:ℤ)
    else
      (-22295347200000000:ℤ)))))
    else
      (if j.val < 36 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-557383680000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 39 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (if j.val < 41 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 63 then
      (if j.val < 52 then
      (if j.val < 47 then
      (if j.val < 44 then
      (if j.val < 43 then
      (0:ℤ)
    else
      (12725312173274824704000000:ℤ))
    else
      (if j.val < 45 then
      (318132804331870617600000000:ℤ)
    else
      (if j.val < 46 then
      (7953320108296765440000000000:ℤ)
    else
      (198833002707419136000000000000:ℤ))))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-113486101252619511117926891520000000000:ℤ)
    else
      (if j.val < 59 then
      (-2837152531315487777948172288000000000000:ℤ)
    else
      (-70928813282887194448704307200000000000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 73 then
      (if j.val < 68 then
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (40483392476824110557895043050482171904000000000000:ℤ)
    else
      (if j.val < 72 then
      (1012084811920602763947376076262054297600000000000000:ℤ)
    else
      (25302120298015069098684401906551357440000000000000000:ℤ)))))
    else
      (if j.val < 78 then
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 81 then
      (if j.val < 79 then
      (0:ℤ)
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 82 then
      (0:ℤ)
    else
      (if j.val < 83 then
      (-361036516441864599287782274387778860003906027520000000000000000:ℤ)
    else
      (-9025912911046614982194556859694471500097650688000000000000000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK16L3D7
