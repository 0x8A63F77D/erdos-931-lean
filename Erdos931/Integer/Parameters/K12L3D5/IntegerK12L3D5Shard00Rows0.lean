module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 12+3, integer slope 5: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 60→Col 5 := fun i =>
  (if i.val < 30 then
      (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      ⟨0,0,0,by decide⟩
    else
      (if i.val < 2 then
      ⟨2,0,0,by decide⟩
    else
      ⟨4,0,0,by decide⟩))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      ⟨6,0,0,by decide⟩
    else
      ⟨8,0,0,by decide⟩)
    else
      (if i.val < 6 then
      ⟨10,0,0,by decide⟩
    else
      ⟨12,0,0,by decide⟩)))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      ⟨14,0,0,by decide⟩
    else
      ⟨16,0,0,by decide⟩)
    else
      (if i.val < 10 then
      ⟨0,2,0,by decide⟩
    else
      ⟨2,2,0,by decide⟩))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      ⟨4,2,0,by decide⟩
    else
      ⟨6,2,0,by decide⟩)
    else
      (if i.val < 14 then
      ⟨1,0,1,by decide⟩
    else
      ⟨3,0,1,by decide⟩))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      ⟨5,0,1,by decide⟩
    else
      (if i.val < 17 then
      ⟨7,0,1,by decide⟩
    else
      ⟨9,0,1,by decide⟩))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      ⟨11,0,1,by decide⟩
    else
      ⟨13,0,1,by decide⟩)
    else
      (if i.val < 21 then
      ⟨15,0,1,by decide⟩
    else
      ⟨1,2,1,by decide⟩)))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      ⟨3,2,1,by decide⟩
    else
      ⟨5,2,1,by decide⟩)
    else
      (if i.val < 25 then
      ⟨0,0,2,by decide⟩
    else
      ⟨2,0,2,by decide⟩))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      ⟨4,0,2,by decide⟩
    else
      ⟨6,0,2,by decide⟩)
    else
      (if i.val < 29 then
      ⟨8,0,2,by decide⟩
    else
      ⟨10,0,2,by decide⟩)))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      ⟨12,0,2,by decide⟩
    else
      (if i.val < 32 then
      ⟨14,0,2,by decide⟩
    else
      ⟨0,2,2,by decide⟩))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      ⟨2,2,2,by decide⟩
    else
      ⟨4,2,2,by decide⟩)
    else
      (if i.val < 36 then
      ⟨1,0,3,by decide⟩
    else
      ⟨3,0,3,by decide⟩)))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      ⟨5,0,3,by decide⟩
    else
      ⟨7,0,3,by decide⟩)
    else
      (if i.val < 40 then
      ⟨9,0,3,by decide⟩
    else
      ⟨11,0,3,by decide⟩))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      ⟨13,0,3,by decide⟩
    else
      ⟨1,2,3,by decide⟩)
    else
      (if i.val < 44 then
      ⟨3,2,3,by decide⟩
    else
      ⟨0,0,4,by decide⟩))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      ⟨2,0,4,by decide⟩
    else
      (if i.val < 47 then
      ⟨4,0,4,by decide⟩
    else
      ⟨6,0,4,by decide⟩))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      ⟨8,0,4,by decide⟩
    else
      ⟨10,0,4,by decide⟩)
    else
      (if i.val < 51 then
      ⟨12,0,4,by decide⟩
    else
      ⟨0,2,4,by decide⟩)))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      ⟨2,2,4,by decide⟩
    else
      ⟨1,0,5,by decide⟩)
    else
      (if i.val < 55 then
      ⟨3,0,5,by decide⟩
    else
      ⟨5,0,5,by decide⟩))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      ⟨7,0,5,by decide⟩
    else
      ⟨9,0,5,by decide⟩)
    else
      (if i.val < 59 then
      ⟨11,0,5,by decide⟩
    else
      ⟨1,2,5,by decide⟩))))))
def rowRow0 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (44236800:ℤ)
    else
      (44236800:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (44236800:ℤ)
    else
      (if j.val < 17 then
      (44236800:ℤ)
    else
      (44236800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (44236800:ℤ)
    else
      (44236800:ℤ))
    else
      (if j.val < 21 then
      (44236800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ))
    else
      (if j.val < 29 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1956894474240000:ℤ)
    else
      (if j.val < 32 then
      (1956894474240000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (86566749478060032000000:ℤ)
    else
      (86566749478060032000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (86566749478060032000000:ℤ)
    else
      (86566749478060032000000:ℤ))
    else
      (if j.val < 40 then
      (86566749478060032000000:ℤ)
    else
      (86566749478060032000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (86566749478060032000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (3829435983311046023577600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (3829435983311046023577600000000:ℤ)
    else
      (if j.val < 47 then
      (3829435983311046023577600000000:ℤ)
    else
      (3829435983311046023577600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (3829435983311046023577600000000:ℤ)
    else
      (3829435983311046023577600000000:ℤ))
    else
      (if j.val < 51 then
      (3829435983311046023577600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (169401993706534080735797575680000000000:ℤ))
    else
      (if j.val < 55 then
      (169401993706534080735797575680000000000:ℤ)
    else
      (169401993706534080735797575680000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (169401993706534080735797575680000000000:ℤ)
    else
      (169401993706534080735797575680000000000:ℤ))
    else
      (if j.val < 59 then
      (169401993706534080735797575680000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow1 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (1:ℤ)
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 21 then
      (1:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (88473600:ℤ)
    else
      (88473600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (88473600:ℤ)
    else
      (88473600:ℤ))
    else
      (if j.val < 29 then
      (88473600:ℤ)
    else
      (88473600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (88473600:ℤ)
    else
      (if j.val < 32 then
      (88473600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (5870683422720000:ℤ)
    else
      (5870683422720000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (5870683422720000:ℤ)
    else
      (5870683422720000:ℤ))
    else
      (if j.val < 40 then
      (5870683422720000:ℤ)
    else
      (5870683422720000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (5870683422720000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (346266997912240128000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (346266997912240128000000:ℤ)
    else
      (if j.val < 47 then
      (346266997912240128000000:ℤ)
    else
      (346266997912240128000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (346266997912240128000000:ℤ)
    else
      (346266997912240128000000:ℤ))
    else
      (if j.val < 51 then
      (346266997912240128000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (19147179916555230117888000000000:ℤ))
    else
      (if j.val < 55 then
      (19147179916555230117888000000000:ℤ)
    else
      (19147179916555230117888000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (19147179916555230117888000000000:ℤ)
    else
      (19147179916555230117888000000000:ℤ))
    else
      (if j.val < 59 then
      (19147179916555230117888000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow2 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (88473600:ℤ)
    else
      (88473600:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (88473600:ℤ)
    else
      (if j.val < 17 then
      (88473600:ℤ)
    else
      (88473600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (88473600:ℤ)
    else
      (88473600:ℤ))
    else
      (if j.val < 21 then
      (88473600:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (7827577896960000:ℤ)
    else
      (7827577896960000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (7827577896960000:ℤ)
    else
      (7827577896960000:ℤ))
    else
      (if j.val < 29 then
      (7827577896960000:ℤ)
    else
      (7827577896960000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (7827577896960000:ℤ)
    else
      (if j.val < 32 then
      (7827577896960000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (692533995824480256000000:ℤ)
    else
      (692533995824480256000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (692533995824480256000000:ℤ)
    else
      (692533995824480256000000:ℤ))
    else
      (if j.val < 40 then
      (692533995824480256000000:ℤ)
    else
      (692533995824480256000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (692533995824480256000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (61270975732976736377241600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (61270975732976736377241600000000:ℤ)
    else
      (if j.val < 47 then
      (61270975732976736377241600000000:ℤ)
    else
      (61270975732976736377241600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (61270975732976736377241600000000:ℤ)
    else
      (61270975732976736377241600000000:ℤ))
    else
      (if j.val < 51 then
      (61270975732976736377241600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (5420863798609090583545522421760000000000:ℤ))
    else
      (if j.val < 55 then
      (5420863798609090583545522421760000000000:ℤ)
    else
      (5420863798609090583545522421760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (5420863798609090583545522421760000000000:ℤ)
    else
      (5420863798609090583545522421760000000000:ℤ))
    else
      (if j.val < 59 then
      (5420863798609090583545522421760000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow3 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 14 then
      (-22118400:ℤ)
    else
      (-22118400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-22118400:ℤ)
    else
      (if j.val < 17 then
      (-22118400:ℤ)
    else
      (-22118400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-22118400:ℤ)
    else
      (-22118400:ℤ))
    else
      (if j.val < 21 then
      (-22118400:ℤ)
    else
      (-88473600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-88473600:ℤ)
    else
      (-88473600:ℤ))
    else
      (if j.val < 25 then
      (489223618560000:ℤ)
    else
      (489223618560000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (489223618560000:ℤ)
    else
      (489223618560000:ℤ))
    else
      (if j.val < 29 then
      (489223618560000:ℤ)
    else
      (489223618560000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (489223618560000:ℤ)
    else
      (if j.val < 32 then
      (489223618560000:ℤ)
    else
      (1956894474240000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ))
    else
      (if j.val < 36 then
      (-10820843684757504000000:ℤ)
    else
      (-10820843684757504000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-10820843684757504000000:ℤ)
    else
      (-10820843684757504000000:ℤ))
    else
      (if j.val < 40 then
      (-10820843684757504000000:ℤ)
    else
      (-10820843684757504000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-10820843684757504000000:ℤ)
    else
      (-43283374739030016000000:ℤ))
    else
      (if j.val < 44 then
      (-43283374739030016000000:ℤ)
    else
      (239339748956940376473600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (239339748956940376473600000000:ℤ)
    else
      (if j.val < 47 then
      (239339748956940376473600000000:ℤ)
    else
      (239339748956940376473600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (239339748956940376473600000000:ℤ)
    else
      (239339748956940376473600000000:ℤ))
    else
      (if j.val < 51 then
      (239339748956940376473600000000:ℤ)
    else
      (957358995827761505894400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (957358995827761505894400000000:ℤ)
    else
      (-5293812303329190022993674240000000000:ℤ))
    else
      (if j.val < 55 then
      (-5293812303329190022993674240000000000:ℤ)
    else
      (-5293812303329190022993674240000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-5293812303329190022993674240000000000:ℤ)
    else
      (-5293812303329190022993674240000000000:ℤ))
    else
      (if j.val < 59 then
      (-5293812303329190022993674240000000000:ℤ)
    else
      (-21175249213316760091974696960000000000:ℤ)))))))
def rowRow4 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (1:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (1:ℤ)
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 21 then
      (1:ℤ)
    else
      (4:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 25 then
      (-44236800:ℤ)
    else
      (-44236800:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-44236800:ℤ)
    else
      (-44236800:ℤ))
    else
      (if j.val < 29 then
      (-44236800:ℤ)
    else
      (-44236800:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-44236800:ℤ)
    else
      (if j.val < 32 then
      (-44236800:ℤ)
    else
      (-176947200:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-176947200:ℤ)
    else
      (-176947200:ℤ))
    else
      (if j.val < 36 then
      (1467670855680000:ℤ)
    else
      (1467670855680000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1467670855680000:ℤ)
    else
      (1467670855680000:ℤ))
    else
      (if j.val < 40 then
      (1467670855680000:ℤ)
    else
      (1467670855680000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1467670855680000:ℤ)
    else
      (5870683422720000:ℤ))
    else
      (if j.val < 44 then
      (5870683422720000:ℤ)
    else
      (-43283374739030016000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-43283374739030016000000:ℤ)
    else
      (if j.val < 47 then
      (-43283374739030016000000:ℤ)
    else
      (-43283374739030016000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-43283374739030016000000:ℤ)
    else
      (-43283374739030016000000:ℤ))
    else
      (if j.val < 51 then
      (-43283374739030016000000:ℤ)
    else
      (-173133498956120064000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-173133498956120064000000:ℤ)
    else
      (1196698744784701882368000000000:ℤ))
    else
      (if j.val < 55 then
      (1196698744784701882368000000000:ℤ)
    else
      (1196698744784701882368000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1196698744784701882368000000000:ℤ)
    else
      (1196698744784701882368000000000:ℤ))
    else
      (if j.val < 59 then
      (1196698744784701882368000000000:ℤ)
    else
      (4786794979138807529472000000000:ℤ)))))))
def rowRow5 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (1:ℤ)
    else
      (1:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 6 then
      (1:ℤ)
    else
      (1:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 14 then
      (-44236800:ℤ)
    else
      (-44236800:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-44236800:ℤ)
    else
      (if j.val < 17 then
      (-44236800:ℤ)
    else
      (-44236800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-44236800:ℤ)
    else
      (-44236800:ℤ))
    else
      (if j.val < 21 then
      (-44236800:ℤ)
    else
      (-176947200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-176947200:ℤ)
    else
      (-176947200:ℤ))
    else
      (if j.val < 25 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ))
    else
      (if j.val < 29 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1956894474240000:ℤ)
    else
      (if j.val < 32 then
      (1956894474240000:ℤ)
    else
      (7827577896960000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (7827577896960000:ℤ)
    else
      (7827577896960000:ℤ))
    else
      (if j.val < 36 then
      (-86566749478060032000000:ℤ)
    else
      (-86566749478060032000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-86566749478060032000000:ℤ)
    else
      (-86566749478060032000000:ℤ))
    else
      (if j.val < 40 then
      (-86566749478060032000000:ℤ)
    else
      (-86566749478060032000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-86566749478060032000000:ℤ)
    else
      (-346266997912240128000000:ℤ))
    else
      (if j.val < 44 then
      (-346266997912240128000000:ℤ)
    else
      (3829435983311046023577600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (3829435983311046023577600000000:ℤ)
    else
      (if j.val < 47 then
      (3829435983311046023577600000000:ℤ)
    else
      (3829435983311046023577600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (3829435983311046023577600000000:ℤ)
    else
      (3829435983311046023577600000000:ℤ))
    else
      (if j.val < 51 then
      (3829435983311046023577600000000:ℤ)
    else
      (15317743933244184094310400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (15317743933244184094310400000000:ℤ)
    else
      (-169401993706534080735797575680000000000:ℤ))
    else
      (if j.val < 55 then
      (-169401993706534080735797575680000000000:ℤ)
    else
      (-169401993706534080735797575680000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-169401993706534080735797575680000000000:ℤ)
    else
      (-169401993706534080735797575680000000000:ℤ))
    else
      (if j.val < 59 then
      (-169401993706534080735797575680000000000:ℤ)
    else
      (-677607974826136322943190302720000000000:ℤ)))))))
def rowRow6 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (0:ℤ)
    else
      (-88473600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-88473600:ℤ)
    else
      (-88473600:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (1956894474240000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1956894474240000:ℤ)
    else
      (1956894474240000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (-43283374739030016000000:ℤ))
    else
      (if j.val < 44 then
      (-43283374739030016000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (957358995827761505894400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (957358995827761505894400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (-21175249213316760091974696960000000000:ℤ)))))))
def rowRow7 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (6:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 6 then
      (10:ℤ)
    else
      (12:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (14:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (44236800:ℤ)
    else
      (132710400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (221184000:ℤ)
    else
      (if j.val < 17 then
      (309657600:ℤ)
    else
      (398131200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (486604800:ℤ)
    else
      (575078400:ℤ))
    else
      (if j.val < 21 then
      (663552000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (3913788948480000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (7827577896960000:ℤ)
    else
      (11741366845440000:ℤ))
    else
      (if j.val < 29 then
      (15655155793920000:ℤ)
    else
      (19568944742400000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (23482733690880000:ℤ)
    else
      (if j.val < 32 then
      (27396522639360000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (86566749478060032000000:ℤ)
    else
      (259700248434180096000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (432833747390300160000000:ℤ)
    else
      (605967246346420224000000:ℤ))
    else
      (if j.val < 40 then
      (779100745302540288000000:ℤ)
    else
      (952234244258660352000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1125367743214780416000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (7658871966622092047155200000000:ℤ)
    else
      (if j.val < 47 then
      (15317743933244184094310400000000:ℤ)
    else
      (22976615899866276141465600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (30635487866488368188620800000000:ℤ)
    else
      (38294359833110460235776000000000:ℤ))
    else
      (if j.val < 51 then
      (45953231799732552282931200000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (169401993706534080735797575680000000000:ℤ))
    else
      (if j.val < 55 then
      (508205981119602242207392727040000000000:ℤ)
    else
      (847009968532670403678987878400000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1185813955945738565150583029760000000000:ℤ)
    else
      (1524617943358806726622178181120000000000:ℤ))
    else
      (if j.val < 59 then
      (1863421930771874888093773332480000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow8 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (2:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (6:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 6 then
      (10:ℤ)
    else
      (12:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (14:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (8:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (16:ℤ)
    else
      (24:ℤ))
    else
      (if j.val < 14 then
      (-22118400:ℤ)
    else
      (-66355200:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-110592000:ℤ)
    else
      (if j.val < 17 then
      (-154828800:ℤ)
    else
      (-199065600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-243302400:ℤ)
    else
      (-287539200:ℤ))
    else
      (if j.val < 21 then
      (-331776000:ℤ)
    else
      (-88473600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-265420800:ℤ)
    else
      (-442368000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (978447237120000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1956894474240000:ℤ)
    else
      (2935341711360000:ℤ))
    else
      (if j.val < 29 then
      (3913788948480000:ℤ)
    else
      (4892236185600000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (5870683422720000:ℤ)
    else
      (if j.val < 32 then
      (6849130659840000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (3913788948480000:ℤ)
    else
      (7827577896960000:ℤ))
    else
      (if j.val < 36 then
      (-10820843684757504000000:ℤ)
    else
      (-32462531054272512000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-54104218423787520000000:ℤ)
    else
      (-75745905793302528000000:ℤ))
    else
      (if j.val < 40 then
      (-97387593162817536000000:ℤ)
    else
      (-119029280532332544000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-140670967901847552000000:ℤ)
    else
      (-43283374739030016000000:ℤ))
    else
      (if j.val < 44 then
      (-129850124217090048000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (478679497913880752947200000000:ℤ)
    else
      (if j.val < 47 then
      (957358995827761505894400000000:ℤ)
    else
      (1436038493741642258841600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1914717991655523011788800000000:ℤ)
    else
      (2393397489569403764736000000000:ℤ))
    else
      (if j.val < 51 then
      (2872076987483284517683200000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1914717991655523011788800000000:ℤ)
    else
      (-5293812303329190022993674240000000000:ℤ))
    else
      (if j.val < 55 then
      (-15881436909987570068981022720000000000:ℤ)
    else
      (-26469061516645950114968371200000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-37056686123304330160955719680000000000:ℤ)
    else
      (-47644310729962710206943068160000000000:ℤ))
    else
      (if j.val < 59 then
      (-58231935336621090252930416640000000000:ℤ)
    else
      (-21175249213316760091974696960000000000:ℤ)))))))
def rowRow9 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (-185794560:ℤ)
    else
      (-1672151040:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-15049359360:ℤ)
    else
      (if j.val < 17 then
      (-135444234240:ℤ)
    else
      (-1218998108160:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-10970982973440:ℤ)
    else
      (-98738846760960:ℤ))
    else
      (if j.val < 21 then
      (-888649620848640:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (3835513169510400:ℤ)
    else
      (34519618525593600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (310676566730342400:ℤ)
    else
      (2796089100573081600:ℤ))
    else
      (if j.val < 29 then
      (25164801905157734400:ℤ)
    else
      (226483217146419609600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (2038348954317776486400:ℤ)
    else
      (if j.val < 32 then
      (18345140588859988377600:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (-712617481703390183424000:ℤ)
    else
      (-6413557335330511650816000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-57722016017974604857344000:ℤ)
    else
      (-519498144161771443716096000:ℤ))
    else
      (if j.val < 40 then
      (-4675483297455942993444864000:ℤ)
    else
      (-42079349677103486941003776000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-378714147093931382469033984000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (14711161273487714404175708160000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (132400451461389429637581373440000:ℤ)
    else
      (if j.val < 47 then
      (1191604063152504866738232360960000:ℤ)
    else
      (10724436568372543800644091248640000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (96519929115352894205796821237760000:ℤ)
    else
      (868679362038176047852171391139840000:ℤ))
    else
      (if j.val < 51 then
      (7818114258343584430669542520258560000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-2733253735896689563129487860275609600000:ℤ))
    else
      (if j.val < 55 then
      (-24599283623070206068165390742480486400000:ℤ)
    else
      (-221393552607631854613488516682324377600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-1992541973468686691521396650140919398400000:ℤ)
    else
      (-17932877761218180223692569851268274585600000:ℤ))
    else
      (if j.val < 59 then
      (-161395899850963622013233128661414471270400000:ℤ)
    else
      (0:ℤ)))))))
def rowRow10 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (3:ℤ)
    else
      (27:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (243:ℤ)
    else
      (if j.val < 17 then
      (2187:ℤ)
    else
      (19683:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (177147:ℤ)
    else
      (1594323:ℤ))
    else
      (if j.val < 21 then
      (14348907:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (-123863040:ℤ)
    else
      (-1114767360:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-10032906240:ℤ)
    else
      (-90296156160:ℤ))
    else
      (if j.val < 29 then
      (-812665405440:ℤ)
    else
      (-7313988648960:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-65825897840640:ℤ)
    else
      (if j.val < 32 then
      (-592433080565760:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (34519618525593600:ℤ)
    else
      (310676566730342400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (2796089100573081600:ℤ)
    else
      (25164801905157734400:ℤ))
    else
      (if j.val < 40 then
      (226483217146419609600:ℤ)
    else
      (2038348954317776486400:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (18345140588859988377600:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (-950156642271186911232000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-8551409780440682201088000:ℤ)
    else
      (if j.val < 47 then
      (-76962688023966139809792000:ℤ)
    else
      (-692664192215695258288128000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-6233977729941257324593152000:ℤ)
    else
      (-56105799569471315921338368000:ℤ))
    else
      (if j.val < 51 then
      (-504952196125241843292045312000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (220667419102315716062635622400000:ℤ))
    else
      (if j.val < 55 then
      (1986006771920841444563720601600000:ℤ)
    else
      (17874060947287573001073485414400000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (160866548525588157009661368729600000:ℤ)
    else
      (1447798936730293413086952318566400000:ℤ))
    else
      (if j.val < 59 then
      (13030190430572640717782570867097600000:ℤ)
    else
      (0:ℤ)))))))
def rowRow11 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (-371589120:ℤ)
    else
      (-3344302080:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-30098718720:ℤ)
    else
      (if j.val < 17 then
      (-270888468480:ℤ)
    else
      (-2437996216320:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-21941965946880:ℤ)
    else
      (-197477693521920:ℤ))
    else
      (if j.val < 21 then
      (-1777299241697280:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (15342052678041600:ℤ)
    else
      (138078474102374400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1242706266921369600:ℤ)
    else
      (11184356402292326400:ℤ))
    else
      (if j.val < 29 then
      (100659207620630937600:ℤ)
    else
      (905932868585678438400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (8153395817271105945600:ℤ)
    else
      (if j.val < 32 then
      (73380562355439953510400:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (-5700939853627121467392000:ℤ)
    else
      (-51308458682644093206528000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-461776128143796838858752000:ℤ)
    else
      (-4155985153294171549728768000:ℤ))
    else
      (if j.val < 40 then
      (-37403866379647543947558912000:ℤ)
    else
      (-336634797416827895528030208000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-3029713176751451059752271872000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (235378580375803430466811330560000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (2118407223382230874201301975040000:ℤ)
    else
      (if j.val < 47 then
      (19065665010440077867811717775360000:ℤ)
    else
      (171590985093960700810305459978240000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1544318865845646307292749139804160000:ℤ)
    else
      (13898869792610816765634742258237440000:ℤ))
    else
      (if j.val < 51 then
      (125089828133497350890712680324136960000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-87464119548694066020143611528819507200000:ℤ))
    else
      (if j.val < 55 then
      (-787177075938246594181292503759375564800000:ℤ)
    else
      (-7084593683444219347631632533834380083200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-63761343150997974128684692804509420748800000:ℤ)
    else
      (-573852088358981767158162235240584786739200000:ℤ))
    else
      (if j.val < 59 then
      (-5164668795230835904423460117165263080652800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow12 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (324:ℤ)
    else
      (2916:ℤ))
    else
      (if j.val < 14 then
      (92897280:ℤ)
    else
      (836075520:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (7524679680:ℤ)
    else
      (if j.val < 17 then
      (67722117120:ℤ)
    else
      (609499054080:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (5485491486720:ℤ)
    else
      (49369423380480:ℤ))
    else
      (if j.val < 21 then
      (444324810424320:ℤ)
    else
      (371589120:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (3344302080:ℤ)
    else
      (30098718720:ℤ))
    else
      (if j.val < 25 then
      (958878292377600:ℤ)
    else
      (8629904631398400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (77669141682585600:ℤ)
    else
      (699022275143270400:ℤ))
    else
      (if j.val < 29 then
      (6291200476289433600:ℤ)
    else
      (56620804286604902400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (509587238579444121600:ℤ)
    else
      (if j.val < 32 then
      (4586285147214997094400:ℤ)
    else
      (3835513169510400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (34519618525593600:ℤ)
    else
      (310676566730342400:ℤ))
    else
      (if j.val < 36 then
      (89077185212923772928000:ℤ)
    else
      (801694666916313956352000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (7215252002246825607168000:ℤ)
    else
      (64937268020221430464512000:ℤ))
    else
      (if j.val < 40 then
      (584435412181992874180608000:ℤ)
    else
      (5259918709637935867625472000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (47339268386741422808629248000:ℤ)
    else
      (356308740851695091712000:ℤ))
    else
      (if j.val < 44 then
      (3206778667665255825408000:ℤ)
    else
      (919447579592982150260981760000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (8275028216336839352348835840000:ℤ)
    else
      (if j.val < 47 then
      (74475253947031554171139522560000:ℤ)
    else
      (670277285523283987540255703040000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (6032495569709555887862301327360000:ℤ)
    else
      (54292460127386002990760711946240000:ℤ))
    else
      (if j.val < 51 then
      (488632141146474026916846407516160000:ℤ)
    else
      (3677790318371928601043927040000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (33100112865347357409395343360000:ℤ)
    else
      (85414179246771548847796495633612800000:ℤ))
    else
      (if j.val < 55 then
      (768727613220943939630168460702515200000:ℤ)
    else
      (6918548518988495456671516146322636800000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (62266936670896459110043645316903731200000:ℤ)
    else
      (560402430038068131990392807852133580800000:ℤ))
    else
      (if j.val < 59 then
      (5043621870342613187913535270669202227200000:ℤ)
    else
      (341656716987086195391185982534451200000:ℤ)))))))
def rowRow13 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (3:ℤ)
    else
      (27:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (243:ℤ)
    else
      (if j.val < 17 then
      (2187:ℤ)
    else
      (19683:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (177147:ℤ)
    else
      (1594323:ℤ))
    else
      (if j.val < 21 then
      (14348907:ℤ)
    else
      (12:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (108:ℤ)
    else
      (972:ℤ))
    else
      (if j.val < 25 then
      (61931520:ℤ)
    else
      (557383680:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (5016453120:ℤ)
    else
      (45148078080:ℤ))
    else
      (if j.val < 29 then
      (406332702720:ℤ)
    else
      (3656994324480:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (32912948920320:ℤ)
    else
      (if j.val < 32 then
      (296216540282880:ℤ)
    else
      (247726080:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (2229534720:ℤ)
    else
      (20065812480:ℤ))
    else
      (if j.val < 36 then
      (8629904631398400:ℤ)
    else
      (77669141682585600:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (699022275143270400:ℤ)
    else
      (6291200476289433600:ℤ))
    else
      (if j.val < 40 then
      (56620804286604902400:ℤ)
    else
      (509587238579444121600:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (4586285147214997094400:ℤ)
    else
      (34519618525593600:ℤ))
    else
      (if j.val < 44 then
      (310676566730342400:ℤ)
    else
      (118769580283898363904000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1068926222555085275136000:ℤ)
    else
      (if j.val < 47 then
      (9620336002995767476224000:ℤ)
    else
      (86583024026961907286016000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (779247216242657165574144000:ℤ)
    else
      (7013224946183914490167296000:ℤ))
    else
      (if j.val < 51 then
      (63119024515655230411505664000:ℤ)
    else
      (475078321135593455616000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (4275704890220341100544000:ℤ)
    else
      (13791713693894732253914726400000:ℤ))
    else
      (if j.val < 55 then
      (124125423245052590285232537600000:ℤ)
    else
      (1117128809205473312567092838400000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (10054159282849259813103835545600000:ℤ)
    else
      (90487433545643338317934519910400000:ℤ))
    else
      (if j.val < 59 then
      (814386901910790044861410679193600000:ℤ)
    else
      (55166854775578929015658905600000:ℤ)))))))
def rowRow14 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (9:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (729:ℤ)
    else
      (6561:ℤ))
    else
      (if j.val < 6 then
      (59049:ℤ)
    else
      (531441:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4782969:ℤ)
    else
      (43046721:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (324:ℤ)
    else
      (2916:ℤ))
    else
      (if j.val < 14 then
      (185794560:ℤ)
    else
      (1672151040:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (15049359360:ℤ)
    else
      (if j.val < 17 then
      (135444234240:ℤ)
    else
      (1218998108160:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (10970982973440:ℤ)
    else
      (98738846760960:ℤ))
    else
      (if j.val < 21 then
      (888649620848640:ℤ)
    else
      (743178240:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (6688604160:ℤ)
    else
      (60197437440:ℤ))
    else
      (if j.val < 25 then
      (3835513169510400:ℤ)
    else
      (34519618525593600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (310676566730342400:ℤ)
    else
      (2796089100573081600:ℤ))
    else
      (if j.val < 29 then
      (25164801905157734400:ℤ)
    else
      (226483217146419609600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (2038348954317776486400:ℤ)
    else
      (if j.val < 32 then
      (18345140588859988377600:ℤ)
    else
      (15342052678041600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (138078474102374400:ℤ)
    else
      (1242706266921369600:ℤ))
    else
      (if j.val < 36 then
      (712617481703390183424000:ℤ)
    else
      (6413557335330511650816000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (57722016017974604857344000:ℤ)
    else
      (519498144161771443716096000:ℤ))
    else
      (if j.val < 40 then
      (4675483297455942993444864000:ℤ)
    else
      (42079349677103486941003776000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (378714147093931382469033984000:ℤ)
    else
      (2850469926813560733696000:ℤ))
    else
      (if j.val < 44 then
      (25654229341322046603264000:ℤ)
    else
      (14711161273487714404175708160000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (132400451461389429637581373440000:ℤ)
    else
      (if j.val < 47 then
      (1191604063152504866738232360960000:ℤ)
    else
      (10724436568372543800644091248640000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (96519929115352894205796821237760000:ℤ)
    else
      (868679362038176047852171391139840000:ℤ))
    else
      (if j.val < 51 then
      (7818114258343584430669542520258560000:ℤ)
    else
      (58844645093950857616702832640000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (529601805845557718550325493760000:ℤ)
    else
      (2733253735896689563129487860275609600000:ℤ))
    else
      (if j.val < 55 then
      (24599283623070206068165390742480486400000:ℤ)
    else
      (221393552607631854613488516682324377600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1992541973468686691521396650140919398400000:ℤ)
    else
      (17932877761218180223692569851268274585600000:ℤ))
    else
      (if j.val < 59 then
      (161395899850963622013233128661414471270400000:ℤ)
    else
      (10933014943586758252517951441102438400000:ℤ)))))))
def rowRow15 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (36:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (324:ℤ)
    else
      (2916:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (0:ℤ)
    else
      (371589120:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (3344302080:ℤ)
    else
      (30098718720:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (3835513169510400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (34519618525593600:ℤ)
    else
      (310676566730342400:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (356308740851695091712000:ℤ))
    else
      (if j.val < 44 then
      (3206778667665255825408000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (3677790318371928601043927040000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (33100112865347357409395343360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (341656716987086195391185982534451200000:ℤ)))))))
def rowRow16 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1458:ℤ)
    else
      (17496:ℤ))
    else
      (if j.val < 6 then
      (196830:ℤ)
    else
      (2125764:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (229582512:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (-61931520:ℤ)
    else
      (-1672151040:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-25082265600:ℤ)
    else
      (if j.val < 17 then
      (-316036546560:ℤ)
    else
      (-3656994324480:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-40226937569280:ℤ)
    else
      (-427868335964160:ℤ))
    else
      (if j.val < 21 then
      (-4443248104243200:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (23013079017062400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (414235422307123200:ℤ)
    else
      (5592178201146163200:ℤ))
    else
      (if j.val < 29 then
      (67106138413753958400:ℤ)
    else
      (754944057154732032000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (8153395817271105945600:ℤ)
    else
      (if j.val < 32 then
      (85610656081346612428800:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (-237539160567796727808000:ℤ)
    else
      (-6413557335330511650816000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-96203360029957674762240000:ℤ)
    else
      (-1212162336377466702004224000:ℤ))
    else
      (if j.val < 40 then
      (-14026449892367828980334592000:ℤ)
    else
      (-154290948816046118783680512000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-1641094637407035990699147264000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (88266967640926286425054248960000:ℤ)
    else
      (if j.val < 47 then
      (1588805417536673155650976481280000:ℤ)
    else
      (21448873136745087601288182497280000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (257386477640941051215458189967360000:ℤ)
    else
      (2895597873460586826173904637132800000:ℤ))
    else
      (if j.val < 51 then
      (31272457033374337722678170081034240000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-911084578632229854376495953425203200000:ℤ))
    else
      (if j.val < 55 then
      (-24599283623070206068165390742480486400000:ℤ)
    else
      (-368989254346053091022480861137207296000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-4649264604760268946883258850328811929600000:ℤ)
    else
      (-53798633283654540671077709553804823756800000:ℤ))
    else
      (if j.val < 59 then
      (-591784966120199947381854805091853061324800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow17 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (6:ℤ)
    else
      (108:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1458:ℤ)
    else
      (17496:ℤ))
    else
      (if j.val < 6 then
      (196830:ℤ)
    else
      (2125764:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (22320522:ℤ)
    else
      (229582512:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (24:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (432:ℤ)
    else
      (5832:ℤ))
    else
      (if j.val < 14 then
      (30965760:ℤ)
    else
      (836075520:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (12541132800:ℤ)
    else
      (if j.val < 17 then
      (158018273280:ℤ)
    else
      (1828497162240:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (20113468784640:ℤ)
    else
      (213934167982080:ℤ))
    else
      (if j.val < 21 then
      (2221624052121600:ℤ)
    else
      (123863040:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (3344302080:ℤ)
    else
      (50164531200:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (5753269754265600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (103558855576780800:ℤ)
    else
      (1398044550286540800:ℤ))
    else
      (if j.val < 29 then
      (16776534603438489600:ℤ)
    else
      (188736014288683008000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (2038348954317776486400:ℤ)
    else
      (if j.val < 32 then
      (21402664020336653107200:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (23013079017062400:ℤ)
    else
      (414235422307123200:ℤ))
    else
      (if j.val < 36 then
      (29692395070974590976000:ℤ)
    else
      (801694666916313956352000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (12025420003744709345280000:ℤ)
    else
      (151520292047183337750528000:ℤ))
    else
      (if j.val < 40 then
      (1753306236545978622541824000:ℤ)
    else
      (19286368602005764847960064000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (205136829675879498837393408000:ℤ)
    else
      (118769580283898363904000:ℤ))
    else
      (if j.val < 44 then
      (3206778667665255825408000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (5516685477557892901565890560000:ℤ)
    else
      (if j.val < 47 then
      (99300338596042072228186030080000:ℤ)
    else
      (1340554571046567975080511406080000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (16086654852558815700966136872960000:ℤ)
    else
      (180974867091286676635869039820800000:ℤ))
    else
      (if j.val < 51 then
      (1954528564585896107667385630064640000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (22066741910231571606263562240000:ℤ)
    else
      (28471393082257182949265498544537600000:ℤ))
    else
      (if j.val < 55 then
      (768727613220943939630168460702515200000:ℤ)
    else
      (11530914198314159094452526910537728000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (145289518898758404590101839072775372800000:ℤ)
    else
      (1681207290114204395971178423556400742400000:ℤ))
    else
      (if j.val < 59 then
      (18493280191256248355682962659120408166400000:ℤ)
    else
      (113885572329028731797061994178150400000:ℤ)))))))
def rowRow18 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (619315200:ℤ)
    else
      (15482880000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (387072000000:ℤ)
    else
      (if j.val < 17 then
      (9676800000000:ℤ)
    else
      (241920000000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (6048000000000000:ℤ)
    else
      (151200000000000000:ℤ))
    else
      (if j.val < 21 then
      (3780000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (15342052678041600:ℤ)
    else
      (383551316951040000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (9588782923776000000:ℤ)
    else
      (239719573094400000000:ℤ))
    else
      (if j.val < 29 then
      (5992989327360000000000:ℤ)
    else
      (149824733184000000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (3745618329600000000000000:ℤ)
    else
      (if j.val < 32 then
      (93640458240000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (9501566422711869112320000:ℤ)
    else
      (237539160567796727808000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (5938479014194918195200000000:ℤ)
    else
      (148461975354872954880000000000:ℤ))
    else
      (if j.val < 40 then
      (3711549383871823872000000000000:ℤ)
    else
      (92788734596795596800000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (2319718364919889920000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (235378580375803430466811330560000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (5884464509395085761670283264000000:ℤ)
    else
      (if j.val < 47 then
      (147111612734877144041757081600000000:ℤ)
    else
      (3677790318371928601043927040000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (91944757959298215026098176000000000000:ℤ)
    else
      (2298618948982455375652454400000000000000:ℤ))
    else
      (if j.val < 51 then
      (57465473724561384391311360000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (145773532581156776700239352548032512000000:ℤ))
    else
      (if j.val < 55 then
      (3644338314528919417505983813700812800000000:ℤ)
    else
      (91108457863222985437649595342520320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (2277711446580574635941239883563008000000000000:ℤ)
    else
      (56942786164514365898530997089075200000000000000:ℤ))
    else
      (if j.val < 59 then
      (1423569654112859147463274927226880000000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow19 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (5:ℤ)
    else
      (125:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3125:ℤ)
    else
      (if j.val < 17 then
      (78125:ℤ)
    else
      (1953125:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (48828125:ℤ)
    else
      (1220703125:ℤ))
    else
      (if j.val < 21 then
      (30517578125:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (247726080:ℤ)
    else
      (6193152000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (154828800000:ℤ)
    else
      (3870720000000:ℤ))
    else
      (if j.val < 29 then
      (96768000000000:ℤ)
    else
      (2419200000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (60480000000000000:ℤ)
    else
      (if j.val < 32 then
      (1512000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (230130790170624000:ℤ)
    else
      (5753269754265600000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (143831743856640000000:ℤ)
    else
      (3595793596416000000000:ℤ))
    else
      (if j.val < 40 then
      (89894839910400000000000:ℤ)
    else
      (2247370997760000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (56184274944000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (7601253138169495289856000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (190031328454237382246400000:ℤ)
    else
      (if j.val < 47 then
      (4750783211355934556160000000:ℤ)
    else
      (118769580283898363904000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (2969239507097459097600000000000:ℤ)
    else
      (74230987677436477440000000000000:ℤ))
    else
      (if j.val < 51 then
      (1855774691935911936000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (5884464509395085761670283264000000:ℤ))
    else
      (if j.val < 55 then
      (147111612734877144041757081600000000:ℤ)
    else
      (3677790318371928601043927040000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (91944757959298215026098176000000000000:ℤ)
    else
      (2298618948982455375652454400000000000000:ℤ))
    else
      (if j.val < 59 then
      (57465473724561384391311360000000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow20 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (1238630400:ℤ)
    else
      (30965760000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (774144000000:ℤ)
    else
      (if j.val < 17 then
      (19353600000000:ℤ)
    else
      (483840000000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (12096000000000000:ℤ)
    else
      (302400000000000000:ℤ))
    else
      (if j.val < 21 then
      (7560000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (61368210712166400:ℤ)
    else
      (1534205267804160000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (38355131695104000000:ℤ)
    else
      (958878292377600000000:ℤ))
    else
      (if j.val < 29 then
      (23971957309440000000000:ℤ)
    else
      (599298932736000000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (14982473318400000000000000:ℤ)
    else
      (if j.val < 32 then
      (374561832960000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (76012531381694952898560000:ℤ)
    else
      (1900313284542373822464000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (47507832113559345561600000000:ℤ)
    else
      (1187695802838983639040000000000:ℤ))
    else
      (if j.val < 40 then
      (29692395070974590976000000000000:ℤ)
    else
      (742309876774364774400000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (18557746919359119360000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (3766057286012854887468981288960000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (94151432150321372186724532224000000:ℤ)
    else
      (if j.val < 47 then
      (2353785803758034304668113305600000000:ℤ)
    else
      (58844645093950857616702832640000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1471116127348771440417570816000000000000:ℤ)
    else
      (36777903183719286010439270400000000000000:ℤ))
    else
      (if j.val < 51 then
      (919447579592982150260981760000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (4664753042597016854407659281537040384000000:ℤ))
    else
      (if j.val < 55 then
      (116618826064925421360191482038426009600000000:ℤ)
    else
      (2915470651623135534004787050960650240000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (72886766290578388350119676274016256000000000000:ℤ)
    else
      (1822169157264459708752991906850406400000000000000:ℤ))
    else
      (if j.val < 59 then
      (45554228931611492718824797671260160000000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow21 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (100:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2500:ℤ)
    else
      (62500:ℤ))
    else
      (if j.val < 14 then
      (-309657600:ℤ)
    else
      (-7741440000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-193536000000:ℤ)
    else
      (if j.val < 17 then
      (-4838400000000:ℤ)
    else
      (-120960000000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-3024000000000000:ℤ)
    else
      (-75600000000000000:ℤ))
    else
      (if j.val < 21 then
      (-1890000000000000000:ℤ)
    else
      (-1238630400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-30965760000:ℤ)
    else
      (-774144000000:ℤ))
    else
      (if j.val < 25 then
      (3835513169510400:ℤ)
    else
      (95887829237760000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2397195730944000000:ℤ)
    else
      (59929893273600000000:ℤ))
    else
      (if j.val < 29 then
      (1498247331840000000000:ℤ)
    else
      (37456183296000000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (936404582400000000000000:ℤ)
    else
      (if j.val < 32 then
      (23410114560000000000000000:ℤ)
    else
      (15342052678041600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (383551316951040000:ℤ)
    else
      (9588782923776000000:ℤ))
    else
      (if j.val < 36 then
      (-1187695802838983639040000:ℤ)
    else
      (-29692395070974590976000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-742309876774364774400000000:ℤ)
    else
      (-18557746919359119360000000000:ℤ))
    else
      (if j.val < 40 then
      (-463943672983977984000000000000:ℤ)
    else
      (-11598591824599449600000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-289964795614986240000000000000000:ℤ)
    else
      (-4750783211355934556160000:ℤ))
    else
      (if j.val < 44 then
      (-118769580283898363904000000:ℤ)
    else
      (14711161273487714404175708160000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (367779031837192860104392704000000:ℤ)
    else
      (if j.val < 47 then
      (9194475795929821502609817600000000:ℤ)
    else
      (229861894898245537565245440000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (5746547372456138439131136000000000000:ℤ)
    else
      (143663684311403460978278400000000000000:ℤ))
    else
      (if j.val < 51 then
      (3591592107785086524456960000000000000000:ℤ)
    else
      (58844645093950857616702832640000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1471116127348771440417570816000000:ℤ)
    else
      (-4555422893161149271882479767126016000000:ℤ))
    else
      (if j.val < 55 then
      (-113885572329028731797061994178150400000000:ℤ)
    else
      (-2847139308225718294926549854453760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-71178482705642957373163746361344000000000000:ℤ)
    else
      (-1779462067641073934329093659033600000000000000:ℤ))
    else
      (if j.val < 59 then
      (-44486551691026848358227341475840000000000000000:ℤ)
    else
      (-18221691572644597087529919068504064000000:ℤ)))))))
def rowRow22 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (5:ℤ)
    else
      (125:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3125:ℤ)
    else
      (if j.val < 17 then
      (78125:ℤ)
    else
      (1953125:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (48828125:ℤ)
    else
      (1220703125:ℤ))
    else
      (if j.val < 21 then
      (30517578125:ℤ)
    else
      (20:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (500:ℤ)
    else
      (12500:ℤ))
    else
      (if j.val < 25 then
      (-123863040:ℤ)
    else
      (-3096576000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-77414400000:ℤ)
    else
      (-1935360000000:ℤ))
    else
      (if j.val < 29 then
      (-48384000000000:ℤ)
    else
      (-1209600000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-30240000000000000:ℤ)
    else
      (if j.val < 32 then
      (-756000000000000000:ℤ)
    else
      (-495452160:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-12386304000:ℤ)
    else
      (-309657600000:ℤ))
    else
      (if j.val < 36 then
      (57532697542656000:ℤ)
    else
      (1438317438566400000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (35957935964160000000:ℤ)
    else
      (898948399104000000000:ℤ))
    else
      (if j.val < 40 then
      (22473709977600000000000:ℤ)
    else
      (561842749440000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (14046068736000000000000000:ℤ)
    else
      (230130790170624000:ℤ))
    else
      (if j.val < 44 then
      (5753269754265600000:ℤ)
    else
      (-950156642271186911232000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-23753916056779672780800000:ℤ)
    else
      (if j.val < 47 then
      (-593847901419491819520000000:ℤ)
    else
      (-14846197535487295488000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-371154938387182387200000000000:ℤ)
    else
      (-9278873459679559680000000000000:ℤ))
    else
      (if j.val < 51 then
      (-231971836491988992000000000000000:ℤ)
    else
      (-3800626569084747644928000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-95015664227118691123200000:ℤ)
    else
      (367779031837192860104392704000000:ℤ))
    else
      (if j.val < 55 then
      (9194475795929821502609817600000000:ℤ)
    else
      (229861894898245537565245440000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (5746547372456138439131136000000000000:ℤ)
    else
      (143663684311403460978278400000000000000:ℤ))
    else
      (if j.val < 59 then
      (3591592107785086524456960000000000000000:ℤ)
    else
      (1471116127348771440417570816000000:ℤ)))))))
def rowRow23 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (100:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2500:ℤ)
    else
      (62500:ℤ))
    else
      (if j.val < 14 then
      (-619315200:ℤ)
    else
      (-15482880000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-387072000000:ℤ)
    else
      (if j.val < 17 then
      (-9676800000000:ℤ)
    else
      (-241920000000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-6048000000000000:ℤ)
    else
      (-151200000000000000:ℤ))
    else
      (if j.val < 21 then
      (-3780000000000000000:ℤ)
    else
      (-2477260800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-61931520000:ℤ)
    else
      (-1548288000000:ℤ))
    else
      (if j.val < 25 then
      (15342052678041600:ℤ)
    else
      (383551316951040000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (9588782923776000000:ℤ)
    else
      (239719573094400000000:ℤ))
    else
      (if j.val < 29 then
      (5992989327360000000000:ℤ)
    else
      (149824733184000000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (3745618329600000000000000:ℤ)
    else
      (if j.val < 32 then
      (93640458240000000000000000:ℤ)
    else
      (61368210712166400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1534205267804160000:ℤ)
    else
      (38355131695104000000:ℤ))
    else
      (if j.val < 36 then
      (-9501566422711869112320000:ℤ)
    else
      (-237539160567796727808000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-5938479014194918195200000000:ℤ)
    else
      (-148461975354872954880000000000:ℤ))
    else
      (if j.val < 40 then
      (-3711549383871823872000000000000:ℤ)
    else
      (-92788734596795596800000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-2319718364919889920000000000000000:ℤ)
    else
      (-38006265690847476449280000:ℤ))
    else
      (if j.val < 44 then
      (-950156642271186911232000000:ℤ)
    else
      (235378580375803430466811330560000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (5884464509395085761670283264000000:ℤ)
    else
      (if j.val < 47 then
      (147111612734877144041757081600000000:ℤ)
    else
      (3677790318371928601043927040000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (91944757959298215026098176000000000000:ℤ)
    else
      (2298618948982455375652454400000000000000:ℤ))
    else
      (if j.val < 51 then
      (57465473724561384391311360000000000000000:ℤ)
    else
      (941514321503213721867245322240000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (23537858037580343046681133056000000:ℤ)
    else
      (-145773532581156776700239352548032512000000:ℤ))
    else
      (if j.val < 55 then
      (-3644338314528919417505983813700812800000000:ℤ)
    else
      (-91108457863222985437649595342520320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-2277711446580574635941239883563008000000000000:ℤ)
    else
      (-56942786164514365898530997089075200000000000000:ℤ))
    else
      (if j.val < 59 then
      (-1423569654112859147463274927226880000000000000000:ℤ)
    else
      (-583094130324627106800957410192130048000000:ℤ)))))))
def rowRow24 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (100:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2500:ℤ)
    else
      (62500:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (0:ℤ)
    else
      (-1238630400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-30965760000:ℤ)
    else
      (-774144000000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (15342052678041600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (383551316951040000:ℤ)
    else
      (9588782923776000000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (-4750783211355934556160000:ℤ))
    else
      (if j.val < 44 then
      (-118769580283898363904000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (58844645093950857616702832640000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1471116127348771440417570816000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (-18221691572644597087529919068504064000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK12L3D5
