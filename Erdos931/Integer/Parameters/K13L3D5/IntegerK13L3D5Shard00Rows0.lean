module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 13+3, integer slope 5: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK13L3D5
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
      ⟨1,0,0,by decide⟩
    else
      (if i.val < 2 then
      ⟨3,0,0,by decide⟩
    else
      ⟨5,0,0,by decide⟩))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      ⟨7,0,0,by decide⟩
    else
      ⟨9,0,0,by decide⟩)
    else
      (if i.val < 6 then
      ⟨11,0,0,by decide⟩
    else
      ⟨13,0,0,by decide⟩)))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      ⟨15,0,0,by decide⟩
    else
      ⟨17,0,0,by decide⟩)
    else
      (if i.val < 10 then
      ⟨19,0,0,by decide⟩
    else
      ⟨1,2,0,by decide⟩))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      ⟨3,2,0,by decide⟩
    else
      ⟨5,2,0,by decide⟩)
    else
      (if i.val < 14 then
      ⟨7,2,0,by decide⟩
    else
      ⟨9,2,0,by decide⟩))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      ⟨1,0,1,by decide⟩
    else
      (if i.val < 17 then
      ⟨3,0,1,by decide⟩
    else
      ⟨5,0,1,by decide⟩))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      ⟨7,0,1,by decide⟩
    else
      ⟨9,0,1,by decide⟩)
    else
      (if i.val < 21 then
      ⟨11,0,1,by decide⟩
    else
      ⟨13,0,1,by decide⟩)))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      ⟨15,0,1,by decide⟩
    else
      ⟨17,0,1,by decide⟩)
    else
      (if i.val < 25 then
      ⟨1,2,1,by decide⟩
    else
      ⟨3,2,1,by decide⟩))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      ⟨5,2,1,by decide⟩
    else
      ⟨7,2,1,by decide⟩)
    else
      (if i.val < 29 then
      ⟨1,0,2,by decide⟩
    else
      ⟨3,0,2,by decide⟩)))))
    else
      (if i.val < 45 then
      (if i.val < 37 then
      (if i.val < 33 then
      (if i.val < 31 then
      ⟨5,0,2,by decide⟩
    else
      (if i.val < 32 then
      ⟨7,0,2,by decide⟩
    else
      ⟨9,0,2,by decide⟩))
    else
      (if i.val < 35 then
      (if i.val < 34 then
      ⟨11,0,2,by decide⟩
    else
      ⟨13,0,2,by decide⟩)
    else
      (if i.val < 36 then
      ⟨15,0,2,by decide⟩
    else
      ⟨1,2,2,by decide⟩)))
    else
      (if i.val < 41 then
      (if i.val < 39 then
      (if i.val < 38 then
      ⟨3,2,2,by decide⟩
    else
      ⟨5,2,2,by decide⟩)
    else
      (if i.val < 40 then
      ⟨1,0,3,by decide⟩
    else
      ⟨3,0,3,by decide⟩))
    else
      (if i.val < 43 then
      (if i.val < 42 then
      ⟨5,0,3,by decide⟩
    else
      ⟨7,0,3,by decide⟩)
    else
      (if i.val < 44 then
      ⟨9,0,3,by decide⟩
    else
      ⟨11,0,3,by decide⟩))))
    else
      (if i.val < 52 then
      (if i.val < 48 then
      (if i.val < 46 then
      ⟨13,0,3,by decide⟩
    else
      (if i.val < 47 then
      ⟨1,2,3,by decide⟩
    else
      ⟨3,2,3,by decide⟩))
    else
      (if i.val < 50 then
      (if i.val < 49 then
      ⟨1,0,4,by decide⟩
    else
      ⟨3,0,4,by decide⟩)
    else
      (if i.val < 51 then
      ⟨5,0,4,by decide⟩
    else
      ⟨7,0,4,by decide⟩)))
    else
      (if i.val < 56 then
      (if i.val < 54 then
      (if i.val < 53 then
      ⟨9,0,4,by decide⟩
    else
      ⟨11,0,4,by decide⟩)
    else
      (if i.val < 55 then
      ⟨1,2,4,by decide⟩
    else
      ⟨1,0,5,by decide⟩))
    else
      (if i.val < 58 then
      (if i.val < 57 then
      ⟨3,0,5,by decide⟩
    else
      ⟨5,0,5,by decide⟩)
    else
      (if i.val < 59 then
      ⟨7,0,5,by decide⟩
    else
      ⟨9,0,5,by decide⟩))))))
def rowRow0 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-530841600:ℤ)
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
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (281792804290560000:ℤ)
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
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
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
      (-149587343098087735296000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (79407184549937850344905113600000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-42152636897984288377649982351605760000000000:ℤ)))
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
      (0:ℤ)))))))
def rowRow1 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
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
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (265420800:ℤ)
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
      (1061683200:ℤ)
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
      (70448201072640000:ℤ)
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
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (281792804290560000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (18698417887260966912000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (74793671549043867648000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (4962949034371115646556569600000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (19851796137484462586226278400000000:ℤ)
    else
      (1317269903062009011801561948487680000000000:ℤ)))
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
      (0:ℤ)))))))
def rowRow2 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (if j.val < 2 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 6 then
      (2048:ℤ)
    else
      (8192:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 10 then
      (524288:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (1238630400:ℤ)
    else
      (if j.val < 17 then
      (4954521600:ℤ)
    else
      (19818086400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (79272345600:ℤ)
    else
      (317089382400:ℤ))
    else
      (if j.val < 21 then
      (1268357529600:ℤ)
    else
      (5073430118400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (20293720473600:ℤ)
    else
      (81174881894400:ℤ))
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
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (12273642142433280000:ℤ)
    else
      (if j.val < 32 then
      (49094568569733120000:ℤ)
    else
      (196378274278932480000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (785513097115729920000:ℤ)
    else
      (3142052388462919680000:ℤ))
    else
      (if j.val < 36 then
      (12568209553851678720000:ℤ)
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
      (475078321135593455616000000:ℤ)
    else
      (1900313284542373822464000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (7601253138169495289856000000:ℤ)
    else
      (30405012552677981159424000000:ℤ))
    else
      (if j.val < 44 then
      (121620050210711924637696000000:ℤ)
    else
      (486480200842847698550784000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1945920803371390794203136000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (294223225469754288083514163200000000:ℤ)
    else
      (1176892901879017152334056652800000000:ℤ))
    else
      (if j.val < 51 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (18830286430064274437344906444800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (75321145720257097749379625779200000000:ℤ)
    else
      (301284582881028390997518503116800000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (182216915726445970875299190685040640000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (728867662905783883501196762740162560000000000:ℤ)
    else
      (2915470651623135534004787050960650240000000000:ℤ))
    else
      (if j.val < 59 then
      (11661882606492542136019148203842600960000000000:ℤ)
    else
      (46647530425970168544076592815370403840000000000:ℤ)))))))
def rowRow3 (j : Fin 60) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2:ℤ)
    else
      (if j.val < 17 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 21 then
      (2048:ℤ)
    else
      (8192:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (32768:ℤ)
    else
      (131072:ℤ))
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
      (2477260800:ℤ)
    else
      (9909043200:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (39636172800:ℤ)
    else
      (if j.val < 32 then
      (158544691200:ℤ)
    else
      (634178764800:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (2536715059200:ℤ)
    else
      (10146860236800:ℤ))
    else
      (if j.val < 36 then
      (40587440947200:ℤ)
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
      (2301307901706240000:ℤ)
    else
      (9205231606824960000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (36820926427299840000:ℤ)
    else
      (147283705709199360000:ℤ))
    else
      (if j.val < 44 then
      (589134822836797440000:ℤ)
    else
      (2356539291347189760000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (9426157165388759040000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1900313284542373822464000000:ℤ)
    else
      (7601253138169495289856000000:ℤ))
    else
      (if j.val < 51 then
      (30405012552677981159424000000:ℤ)
    else
      (121620050210711924637696000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (486480200842847698550784000000:ℤ)
    else
      (1945920803371390794203136000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (1471116127348771440417570816000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (5884464509395085761670283264000000000:ℤ)
    else
      (23537858037580343046681133056000000000:ℤ))
    else
      (if j.val < 59 then
      (94151432150321372186724532224000000000:ℤ)
    else
      (376605728601285488746898128896000000000:ℤ)))))))
def rowRow4 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (if j.val < 2 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 6 then
      (2048:ℤ)
    else
      (8192:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 10 then
      (524288:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2477260800:ℤ)
    else
      (if j.val < 17 then
      (9909043200:ℤ)
    else
      (39636172800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (158544691200:ℤ)
    else
      (634178764800:ℤ))
    else
      (if j.val < 21 then
      (2536715059200:ℤ)
    else
      (10146860236800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (40587440947200:ℤ)
    else
      (162349763788800:ℤ))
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
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (49094568569733120000:ℤ)
    else
      (if j.val < 32 then
      (196378274278932480000:ℤ)
    else
      (785513097115729920000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (3142052388462919680000:ℤ)
    else
      (12568209553851678720000:ℤ))
    else
      (if j.val < 36 then
      (50272838215406714880000:ℤ)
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
      (3800626569084747644928000000:ℤ)
    else
      (15202506276338990579712000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (60810025105355962318848000000:ℤ)
    else
      (243240100421423849275392000000:ℤ))
    else
      (if j.val < 44 then
      (972960401685695397101568000000:ℤ)
    else
      (3891841606742781588406272000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (15567366426971126353625088000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (18830286430064274437344906444800000000:ℤ))
    else
      (if j.val < 51 then
      (75321145720257097749379625779200000000:ℤ)
    else
      (301284582881028390997518503116800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (1205138331524113563990074012467200000000:ℤ)
    else
      (4820553326096454255960296049868800000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (5830941303246271068009574101921300480000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (23323765212985084272038296407685201920000000000:ℤ)
    else
      (93295060851940337088153185630740807680000000000:ℤ))
    else
      (if j.val < 59 then
      (373180243407761348352612742522963230720000000000:ℤ)
    else
      (1492720973631045393410450970091852922880000000000:ℤ)))))))
def rowRow5 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (if j.val < 2 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 6 then
      (2048:ℤ)
    else
      (8192:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 10 then
      (524288:ℤ)
    else
      (8:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (32:ℤ)
    else
      (128:ℤ))
    else
      (if j.val < 14 then
      (512:ℤ)
    else
      (2048:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-619315200:ℤ)
    else
      (if j.val < 17 then
      (-2477260800:ℤ)
    else
      (-9909043200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-39636172800:ℤ)
    else
      (-158544691200:ℤ))
    else
      (if j.val < 21 then
      (-634178764800:ℤ)
    else
      (-2536715059200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-10146860236800:ℤ)
    else
      (-40587440947200:ℤ))
    else
      (if j.val < 25 then
      (-2477260800:ℤ)
    else
      (-9909043200:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-39636172800:ℤ)
    else
      (-158544691200:ℤ))
    else
      (if j.val < 29 then
      (191775658475520000:ℤ)
    else
      (767102633902080000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (3068410535608320000:ℤ)
    else
      (if j.val < 32 then
      (12273642142433280000:ℤ)
    else
      (49094568569733120000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (196378274278932480000:ℤ)
    else
      (785513097115729920000:ℤ))
    else
      (if j.val < 36 then
      (3142052388462919680000:ℤ)
    else
      (767102633902080000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))
    else
      (if j.val < 40 then
      (-59384790141949181952000000:ℤ)
    else
      (-237539160567796727808000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-950156642271186911232000000:ℤ)
    else
      (-3800626569084747644928000000:ℤ))
    else
      (if j.val < 44 then
      (-15202506276338990579712000000:ℤ)
    else
      (-60810025105355962318848000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-243240100421423849275392000000:ℤ)
    else
      (if j.val < 47 then
      (-237539160567796727808000000:ℤ)
    else
      (-950156642271186911232000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (18388951591859643005219635200000000:ℤ)
    else
      (73555806367438572020878540800000000:ℤ))
    else
      (if j.val < 51 then
      (294223225469754288083514163200000000:ℤ)
    else
      (1176892901879017152334056652800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (18830286430064274437344906444800000000:ℤ))
    else
      (if j.val < 55 then
      (73555806367438572020878540800000000:ℤ)
    else
      (-5694278616451436589853099708907520000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-22777114465805746359412398835630080000000000:ℤ)
    else
      (-91108457863222985437649595342520320000000000:ℤ))
    else
      (if j.val < 59 then
      (-364433831452891941750598381370081280000000000:ℤ)
    else
      (-1457735325811567767002393525480325120000000000:ℤ)))))))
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2:ℤ)
    else
      (if j.val < 17 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 21 then
      (2048:ℤ)
    else
      (8192:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (32768:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 25 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 29 then
      (-1238630400:ℤ)
    else
      (-4954521600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-19818086400:ℤ)
    else
      (if j.val < 32 then
      (-79272345600:ℤ)
    else
      (-317089382400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-1268357529600:ℤ)
    else
      (-5073430118400:ℤ))
    else
      (if j.val < 36 then
      (-20293720473600:ℤ)
    else
      (-4954521600:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-19818086400:ℤ)
    else
      (-79272345600:ℤ))
    else
      (if j.val < 40 then
      (575326975426560000:ℤ)
    else
      (2301307901706240000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (9205231606824960000:ℤ)
    else
      (36820926427299840000:ℤ))
    else
      (if j.val < 44 then
      (147283705709199360000:ℤ)
    else
      (589134822836797440000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (2356539291347189760000:ℤ)
    else
      (if j.val < 47 then
      (2301307901706240000:ℤ)
    else
      (9205231606824960000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-237539160567796727808000000:ℤ)
    else
      (-950156642271186911232000000:ℤ))
    else
      (if j.val < 51 then
      (-3800626569084747644928000000:ℤ)
    else
      (-15202506276338990579712000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-60810025105355962318848000000:ℤ)
    else
      (-243240100421423849275392000000:ℤ))
    else
      (if j.val < 55 then
      (-950156642271186911232000000:ℤ)
    else
      (91944757959298215026098176000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (367779031837192860104392704000000000:ℤ)
    else
      (1471116127348771440417570816000000000:ℤ))
    else
      (if j.val < 59 then
      (5884464509395085761670283264000000000:ℤ)
    else
      (23537858037580343046681133056000000000:ℤ)))))))
def rowRow7 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (2:ℤ)
    else
      (if j.val < 2 then
      (8:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (128:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 6 then
      (2048:ℤ)
    else
      (8192:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (32768:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 10 then
      (524288:ℤ)
    else
      (8:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (32:ℤ)
    else
      (128:ℤ))
    else
      (if j.val < 14 then
      (512:ℤ)
    else
      (2048:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-1238630400:ℤ)
    else
      (if j.val < 17 then
      (-4954521600:ℤ)
    else
      (-19818086400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-79272345600:ℤ)
    else
      (-317089382400:ℤ))
    else
      (if j.val < 21 then
      (-1268357529600:ℤ)
    else
      (-5073430118400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-20293720473600:ℤ)
    else
      (-81174881894400:ℤ))
    else
      (if j.val < 25 then
      (-4954521600:ℤ)
    else
      (-19818086400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-79272345600:ℤ)
    else
      (-317089382400:ℤ))
    else
      (if j.val < 29 then
      (767102633902080000:ℤ)
    else
      (3068410535608320000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (12273642142433280000:ℤ)
    else
      (if j.val < 32 then
      (49094568569733120000:ℤ)
    else
      (196378274278932480000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (785513097115729920000:ℤ)
    else
      (3142052388462919680000:ℤ))
    else
      (if j.val < 36 then
      (12568209553851678720000:ℤ)
    else
      (3068410535608320000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (12273642142433280000:ℤ)
    else
      (49094568569733120000:ℤ))
    else
      (if j.val < 40 then
      (-475078321135593455616000000:ℤ)
    else
      (-1900313284542373822464000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-7601253138169495289856000000:ℤ)
    else
      (-30405012552677981159424000000:ℤ))
    else
      (if j.val < 44 then
      (-121620050210711924637696000000:ℤ)
    else
      (-486480200842847698550784000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-1945920803371390794203136000000:ℤ)
    else
      (if j.val < 47 then
      (-1900313284542373822464000000:ℤ)
    else
      (-7601253138169495289856000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (294223225469754288083514163200000000:ℤ)
    else
      (1176892901879017152334056652800000000:ℤ))
    else
      (if j.val < 51 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (18830286430064274437344906444800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (75321145720257097749379625779200000000:ℤ)
    else
      (301284582881028390997518503116800000000:ℤ))
    else
      (if j.val < 55 then
      (1176892901879017152334056652800000000:ℤ)
    else
      (-182216915726445970875299190685040640000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-728867662905783883501196762740162560000000000:ℤ)
    else
      (-2915470651623135534004787050960650240000000000:ℤ))
    else
      (if j.val < 59 then
      (-11661882606492542136019148203842600960000000000:ℤ)
    else
      (-46647530425970168544076592815370403840000000000:ℤ)))))))
def rowRow8 (j : Fin 60) : ℤ :=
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
      (8:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (32:ℤ)
    else
      (128:ℤ))
    else
      (if j.val < 14 then
      (512:ℤ)
    else
      (2048:ℤ)))))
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
      (-2477260800:ℤ)
    else
      (-9909043200:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-39636172800:ℤ)
    else
      (-158544691200:ℤ))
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
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (767102633902080000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (3068410535608320000:ℤ)
    else
      (12273642142433280000:ℤ))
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (-237539160567796727808000000:ℤ)
    else
      (-950156642271186911232000000:ℤ)))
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
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (73555806367438572020878540800000000:ℤ)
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
      (0:ℤ)))))))
def rowRow9 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (12:ℤ)
    else
      (80:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (448:ℤ)
    else
      (2304:ℤ))
    else
      (if j.val < 6 then
      (11264:ℤ)
    else
      (53248:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (245760:ℤ)
    else
      (1114112:ℤ))
    else
      (if j.val < 10 then
      (4980736:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (619315200:ℤ)
    else
      (if j.val < 17 then
      (7431782400:ℤ)
    else
      (49545216000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (277453209600:ℤ)
    else
      (1426902220800:ℤ))
    else
      (if j.val < 21 then
      (6975966412800:ℤ)
    else
      (32977295769600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (152202903552000:ℤ)
    else
      (689986496102400:ℤ))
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
      (383551316951040000:ℤ)
    else
      (4602615803412480000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (30684105356083200000:ℤ)
    else
      (if j.val < 32 then
      (171830989994065920000:ℤ)
    else
      (883702234255196160000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (4320322034136514560000:ℤ)
    else
      (20423340525008977920000:ℤ))
    else
      (if j.val < 36 then
      (94261571653887590400000:ℤ)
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
      (237539160567796727808000000:ℤ)
    else
      (2850469926813560733696000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (19003132845423738224640000000:ℤ)
    else
      (106417543934372934057984000000:ℤ))
    else
      (if j.val < 44 then
      (547290225948203660869632000000:ℤ)
    else
      (2675641104635662342029312000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (12648485221914040162320384000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (147111612734877144041757081600000000:ℤ)
    else
      (1765339352818525728501084979200000000:ℤ))
    else
      (if j.val < 51 then
      (11768929018790171523340566528000000000:ℤ)
    else
      (65906002505224960530707172556800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (338945155741156939872208316006400000000:ℤ)
    else
      (1657065205845656150486351767142400000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (91108457863222985437649595342520320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1093301494358675825251795144110243840000000000:ℤ)
    else
      (7288676629057838835011967627401625600000000000:ℤ))
    else
      (if j.val < 59 then
      (40816589122723897476067018713449103360000000000:ℤ)
    else
      (209913886916865758448344667669166817280000000000:ℤ)))))))
def rowRow10 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (12:ℤ)
    else
      (80:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (448:ℤ)
    else
      (2304:ℤ))
    else
      (if j.val < 6 then
      (11264:ℤ)
    else
      (53248:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (245760:ℤ)
    else
      (1114112:ℤ))
    else
      (if j.val < 10 then
      (4980736:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (48:ℤ)
    else
      (320:ℤ))
    else
      (if j.val < 14 then
      (1792:ℤ)
    else
      (9216:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-309657600:ℤ)
    else
      (if j.val < 17 then
      (-3715891200:ℤ)
    else
      (-24772608000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-138726604800:ℤ)
    else
      (-713451110400:ℤ))
    else
      (if j.val < 21 then
      (-3487983206400:ℤ)
    else
      (-16488647884800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-76101451776000:ℤ)
    else
      (-344993248051200:ℤ))
    else
      (if j.val < 25 then
      (-1238630400:ℤ)
    else
      (-14863564800:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-99090432000:ℤ)
    else
      (-554906419200:ℤ))
    else
      (if j.val < 29 then
      (95887829237760000:ℤ)
    else
      (1150653950853120000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (7671026339020800000:ℤ)
    else
      (if j.val < 32 then
      (42957747498516480000:ℤ)
    else
      (220925558563799040000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1080080508534128640000:ℤ)
    else
      (5105835131252244480000:ℤ))
    else
      (if j.val < 36 then
      (23565392913471897600000:ℤ)
    else
      (383551316951040000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (4602615803412480000:ℤ)
    else
      (30684105356083200000:ℤ))
    else
      (if j.val < 40 then
      (-29692395070974590976000000:ℤ)
    else
      (-356308740851695091712000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-2375391605677967278080000000:ℤ)
    else
      (-13302192991796616757248000000:ℤ))
    else
      (if j.val < 44 then
      (-68411278243525457608704000000:ℤ)
    else
      (-334455138079457792753664000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-1581060652739255020290048000000:ℤ)
    else
      (if j.val < 47 then
      (-118769580283898363904000000:ℤ)
    else
      (-1425234963406780366848000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (9194475795929821502609817600000000:ℤ)
    else
      (110333709551157858031317811200000000:ℤ))
    else
      (if j.val < 51 then
      (735558063674385720208785408000000000:ℤ)
    else
      (4119125156576560033169198284800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (21184072233822308742013019750400000000:ℤ)
    else
      (103566575365353509405396985446400000000:ℤ))
    else
      (if j.val < 55 then
      (36777903183719286010439270400000000:ℤ)
    else
      (-2847139308225718294926549854453760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-34165671698708619539118598253445120000000000:ℤ)
    else
      (-227771144658057463594123988356300800000000000:ℤ))
    else
      (if j.val < 59 then
      (-1275518410085121796127094334795284480000000000:ℤ)
    else
      (-6559808966152054951510770864661463040000000000:ℤ)))))))
def rowRow11 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (16384:ℤ)
    else
      (262144:ℤ))
    else
      (if j.val < 6 then
      (4194304:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ))
    else
      (if j.val < 10 then
      (274877906944:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-3963617280:ℤ)
    else
      (if j.val < 17 then
      (-63417876480:ℤ)
    else
      (-1014686023680:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-16234976378880:ℤ)
    else
      (-259759622062080:ℤ))
    else
      (if j.val < 21 then
      (-4156153952993280:ℤ)
    else
      (-66498463247892480:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-1063975411966279680:ℤ)
    else
      (-17023606591460474880:ℤ))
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
      (3927565485578649600:ℤ)
    else
      (62841047769258393600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1005456764308134297600:ℤ)
    else
      (if j.val < 32 then
      (16087308228930148761600:ℤ)
    else
      (257396931662882380185600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (4118350906606118082969600:ℤ)
    else
      (65893614505697889327513600:ℤ))
    else
      (if j.val < 36 then
      (1054297832091166229240217600:ℤ)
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
      (-3891841606742781588406272000:ℤ)
    else
      (-62269465707884505414500352000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-996311451326152086632005632000:ℤ)
    else
      (-15940983221218433386112090112000:ℤ))
    else
      (if j.val < 44 then
      (-255055731539494934177793441792000:ℤ)
    else
      (-4080891704631918946844695068672000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-65294267274110703149515121098752000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (3856442660877163404768236839895040000:ℤ)
    else
      (61703082574034614476291789438320640000:ℤ))
    else
      (if j.val < 51 then
      (987249321184553831620668631013130240000:ℤ)
    else
      (15795989138952861305930698096210083840000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (252735826223245780894891169539361341440000:ℤ)
    else
      (4043773219571932494318258712629781463040000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-3821365692495476207130754483435143482572800000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-61141851079927619314092071734962295721164800000:ℤ)
    else
      (-978269617278841909025473147759396731538636800000:ℤ))
    else
      (if j.val < 59 then
      (-15652313876461470544407570364150347704618188800000:ℤ)
    else
      (-250437022023383528710521125826405563273891020800000:ℤ)))))))
def rowRow12 (j : Fin 60) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (64:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (16384:ℤ)
    else
      (262144:ℤ))
    else
      (if j.val < 21 then
      (4194304:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ))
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
      (-7927234560:ℤ)
    else
      (-126835752960:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-2029372047360:ℤ)
    else
      (if j.val < 32 then
      (-32469952757760:ℤ)
    else
      (-519519244124160:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-8312307905986560:ℤ)
    else
      (-132996926495784960:ℤ))
    else
      (if j.val < 36 then
      (-2127950823932559360:ℤ)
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
      (11782696456735948800:ℤ)
    else
      (188523143307775180800:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (3016370292924402892800:ℤ)
    else
      (48261924686790446284800:ℤ))
    else
      (if j.val < 44 then
      (772190794988647140556800:ℤ)
    else
      (12355052719818354248908800:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (197680843517093667982540800:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-15567366426971126353625088000:ℤ)
    else
      (-249077862831538021658001408000:ℤ))
    else
      (if j.val < 51 then
      (-3985245805304608346528022528000:ℤ)
    else
      (-63763932884873733544448360448000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-1020222926157979736711173767168000:ℤ)
    else
      (-16323566818527675787378780274688000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (19282213304385817023841184199475200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (308515412870173072381458947191603200000:ℤ)
    else
      (4936246605922769158103343155065651200000:ℤ))
    else
      (if j.val < 59 then
      (78979945694764306529653490481050419200000:ℤ)
    else
      (1263679131116228904474455847696806707200000:ℤ)))))))
def rowRow13 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (16384:ℤ)
    else
      (262144:ℤ))
    else
      (if j.val < 6 then
      (4194304:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ))
    else
      (if j.val < 10 then
      (274877906944:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-7927234560:ℤ)
    else
      (if j.val < 17 then
      (-126835752960:ℤ)
    else
      (-2029372047360:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-32469952757760:ℤ)
    else
      (-519519244124160:ℤ))
    else
      (if j.val < 21 then
      (-8312307905986560:ℤ)
    else
      (-132996926495784960:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-2127950823932559360:ℤ)
    else
      (-34047213182920949760:ℤ))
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
      (15710261942314598400:ℤ)
    else
      (251364191077033574400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (4021827057232537190400:ℤ)
    else
      (if j.val < 32 then
      (64349232915720595046400:ℤ)
    else
      (1029587726651529520742400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (16473403626424472331878400:ℤ)
    else
      (263574458022791557310054400:ℤ))
    else
      (if j.val < 36 then
      (4217191328364664916960870400:ℤ)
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
      (-31134732853942252707250176000:ℤ)
    else
      (-498155725663076043316002816000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-7970491610609216693056045056000:ℤ)
    else
      (-127527865769747467088896720896000:ℤ))
    else
      (if j.val < 44 then
      (-2040445852315959473422347534336000:ℤ)
    else
      (-32647133637055351574757560549376000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-522354138192885625196120968790016000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (61703082574034614476291789438320640000:ℤ)
    else
      (987249321184553831620668631013130240000:ℤ))
    else
      (if j.val < 51 then
      (15795989138952861305930698096210083840000:ℤ)
    else
      (252735826223245780894891169539361341440000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (4043773219571932494318258712629781463040000:ℤ)
    else
      (64700371513150919909092139402076503408640000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-122283702159855238628184143469924591442329600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-1956539234557683818050946295518793463077273600000:ℤ)
    else
      (-31304627752922941088815140728300695409236377600000:ℤ))
    else
      (if j.val < 59 then
      (-500874044046767057421042251652811126547782041600000:ℤ)
    else
      (-8013984704748272918736676026444978024764512665600000:ℤ)))))))
def rowRow14 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (16384:ℤ)
    else
      (262144:ℤ))
    else
      (if j.val < 6 then
      (4194304:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ))
    else
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (256:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 14 then
      (65536:ℤ)
    else
      (1048576:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (1981808640:ℤ)
    else
      (if j.val < 17 then
      (31708938240:ℤ)
    else
      (507343011840:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (8117488189440:ℤ)
    else
      (129879811031040:ℤ))
    else
      (if j.val < 21 then
      (2078076976496640:ℤ)
    else
      (33249231623946240:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (531987705983139840:ℤ)
    else
      (8511803295730237440:ℤ))
    else
      (if j.val < 25 then
      (7927234560:ℤ)
    else
      (126835752960:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2029372047360:ℤ)
    else
      (32469952757760:ℤ))
    else
      (if j.val < 29 then
      (981891371394662400:ℤ)
    else
      (15710261942314598400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (251364191077033574400:ℤ)
    else
      (if j.val < 32 then
      (4021827057232537190400:ℤ)
    else
      (64349232915720595046400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1029587726651529520742400:ℤ)
    else
      (16473403626424472331878400:ℤ))
    else
      (if j.val < 36 then
      (263574458022791557310054400:ℤ)
    else
      (3927565485578649600:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (62841047769258393600:ℤ)
    else
      (1005456764308134297600:ℤ))
    else
      (if j.val < 40 then
      (486480200842847698550784000:ℤ)
    else
      (7783683213485563176812544000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (124538931415769010829000704000:ℤ)
    else
      (1992622902652304173264011264000:ℤ))
    else
      (if j.val < 44 then
      (31881966442436866772224180224000:ℤ)
    else
      (510111463078989868355586883584000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (8161783409263837893689390137344000:ℤ)
    else
      (if j.val < 47 then
      (1945920803371390794203136000:ℤ)
    else
      (31134732853942252707250176000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (241027666304822712798014802493440000:ℤ)
    else
      (3856442660877163404768236839895040000:ℤ))
    else
      (if j.val < 51 then
      (61703082574034614476291789438320640000:ℤ)
    else
      (987249321184553831620668631013130240000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (15795989138952861305930698096210083840000:ℤ)
    else
      (252735826223245780894891169539361341440000:ℤ))
    else
      (if j.val < 55 then
      (964110665219290851192059209973760000:ℤ)
    else
      (119417677890483631472836077607348233830400000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1910682846247738103565377241717571741286400000:ℤ)
    else
      (30570925539963809657046035867481147860582400000:ℤ))
    else
      (if j.val < 59 then
      (489134808639420954512736573879698365769318400000:ℤ)
    else
      (7826156938230735272203785182075173852309094400000:ℤ)))))))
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (4:ℤ)
    else
      (if j.val < 17 then
      (64:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (16384:ℤ)
    else
      (262144:ℤ))
    else
      (if j.val < 21 then
      (4194304:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ))
    else
      (if j.val < 25 then
      (16:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (4096:ℤ)
    else
      (65536:ℤ))
    else
      (if j.val < 29 then
      (3963617280:ℤ)
    else
      (63417876480:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1014686023680:ℤ)
    else
      (if j.val < 32 then
      (16234976378880:ℤ)
    else
      (259759622062080:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (4156153952993280:ℤ)
    else
      (66498463247892480:ℤ))
    else
      (if j.val < 36 then
      (1063975411966279680:ℤ)
    else
      (15854469120:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (253671505920:ℤ)
    else
      (4058744094720:ℤ))
    else
      (if j.val < 40 then
      (2945674114183987200:ℤ)
    else
      (47130785826943795200:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (754092573231100723200:ℤ)
    else
      (12065481171697611571200:ℤ))
    else
      (if j.val < 44 then
      (193047698747161785139200:ℤ)
    else
      (3088763179954588562227200:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (49420210879273416995635200:ℤ)
    else
      (if j.val < 47 then
      (11782696456735948800:ℤ)
    else
      (188523143307775180800:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1945920803371390794203136000:ℤ)
    else
      (31134732853942252707250176000:ℤ))
    else
      (if j.val < 51 then
      (498155725663076043316002816000:ℤ)
    else
      (7970491610609216693056045056000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (127527865769747467088896720896000:ℤ)
    else
      (2040445852315959473422347534336000:ℤ))
    else
      (if j.val < 55 then
      (7783683213485563176812544000:ℤ)
    else
      (1205138331524113563990074012467200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (19282213304385817023841184199475200000:ℤ)
    else
      (308515412870173072381458947191603200000:ℤ))
    else
      (if j.val < 59 then
      (4936246605922769158103343155065651200000:ℤ)
    else
      (78979945694764306529653490481050419200000:ℤ)))))))
def rowRow16 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (4:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (1024:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (16384:ℤ)
    else
      (262144:ℤ))
    else
      (if j.val < 6 then
      (4194304:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1073741824:ℤ)
    else
      (17179869184:ℤ))
    else
      (if j.val < 10 then
      (274877906944:ℤ)
    else
      (16:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (256:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 14 then
      (65536:ℤ)
    else
      (1048576:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3963617280:ℤ)
    else
      (if j.val < 17 then
      (63417876480:ℤ)
    else
      (1014686023680:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (16234976378880:ℤ)
    else
      (259759622062080:ℤ))
    else
      (if j.val < 21 then
      (4156153952993280:ℤ)
    else
      (66498463247892480:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1063975411966279680:ℤ)
    else
      (17023606591460474880:ℤ))
    else
      (if j.val < 25 then
      (15854469120:ℤ)
    else
      (253671505920:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (4058744094720:ℤ)
    else
      (64939905515520:ℤ))
    else
      (if j.val < 29 then
      (3927565485578649600:ℤ)
    else
      (62841047769258393600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1005456764308134297600:ℤ)
    else
      (if j.val < 32 then
      (16087308228930148761600:ℤ)
    else
      (257396931662882380185600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (4118350906606118082969600:ℤ)
    else
      (65893614505697889327513600:ℤ))
    else
      (if j.val < 36 then
      (1054297832091166229240217600:ℤ)
    else
      (15710261942314598400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (251364191077033574400:ℤ)
    else
      (4021827057232537190400:ℤ))
    else
      (if j.val < 40 then
      (3891841606742781588406272000:ℤ)
    else
      (62269465707884505414500352000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (996311451326152086632005632000:ℤ)
    else
      (15940983221218433386112090112000:ℤ))
    else
      (if j.val < 44 then
      (255055731539494934177793441792000:ℤ)
    else
      (4080891704631918946844695068672000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (65294267274110703149515121098752000:ℤ)
    else
      (if j.val < 47 then
      (15567366426971126353625088000:ℤ)
    else
      (249077862831538021658001408000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (3856442660877163404768236839895040000:ℤ)
    else
      (61703082574034614476291789438320640000:ℤ))
    else
      (if j.val < 51 then
      (987249321184553831620668631013130240000:ℤ)
    else
      (15795989138952861305930698096210083840000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (252735826223245780894891169539361341440000:ℤ)
    else
      (4043773219571932494318258712629781463040000:ℤ))
    else
      (if j.val < 55 then
      (15425770643508653619072947359580160000:ℤ)
    else
      (3821365692495476207130754483435143482572800000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (61141851079927619314092071734962295721164800000:ℤ)
    else
      (978269617278841909025473147759396731538636800000:ℤ))
    else
      (if j.val < 59 then
      (15652313876461470544407570364150347704618188800000:ℤ)
    else
      (250437022023383528710521125826405563273891020800000:ℤ)))))))
def rowRow17 (j : Fin 60) : ℤ :=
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
      (16:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (256:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 14 then
      (65536:ℤ)
    else
      (1048576:ℤ)))))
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
      (7927234560:ℤ)
    else
      (126835752960:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2029372047360:ℤ)
    else
      (32469952757760:ℤ))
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
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (3927565485578649600:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (62841047769258393600:ℤ)
    else
      (1005456764308134297600:ℤ))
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
      (0:ℤ)
    else
      (if j.val < 47 then
      (1945920803371390794203136000:ℤ)
    else
      (31134732853942252707250176000:ℤ)))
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
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (964110665219290851192059209973760000:ℤ)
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
      (0:ℤ)))))))
def rowRow18 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (48:ℤ)
    else
      (1280:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (28672:ℤ)
    else
      (589824:ℤ))
    else
      (if j.val < 6 then
      (11534336:ℤ)
    else
      (218103808:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4026531840:ℤ)
    else
      (73014444032:ℤ))
    else
      (if j.val < 10 then
      (1305670057984:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-990904320:ℤ)
    else
      (if j.val < 17 then
      (-47563407360:ℤ)
    else
      (-1268357529600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-28411208663040:ℤ)
    else
      (-584459149639680:ℤ))
    else
      (if j.val < 21 then
      (-11429423370731520:ℤ)
    else
      (-216120005555650560:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-3989907794873548800:ℤ)
    else
      (-72350328013707018240:ℤ))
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
      (981891371394662400:ℤ)
    else
      (47130785826943795200:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1256820955385167872000:ℤ)
    else
      (if j.val < 32 then
      (28152789400627760332800:ℤ)
    else
      (579143096241485355417600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (11325464993166824728166400:ℤ)
    else
      (214154247143518140314419200:ℤ))
    else
      (if j.val < 36 then
      (3953616870341873359650816000:ℤ)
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
      (-972960401685695397101568000:ℤ)
    else
      (-46702099280913379060875264000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-1245389314157690108290007040000:ℤ)
    else
      (-27896720637132258425696157696000:ℤ))
    else
      (if j.val < 44 then
      (-573875395963863601900035244032000:ℤ)
    else
      (-11222452187737777103822911438848000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-212206368640859785235924143570944000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (964110665219290851192059209973760000:ℤ)
    else
      (46277311930525960857218842078740480000:ℤ))
    else
      (if j.val < 51 then
      (1234061651480692289525835788766412800000:ℤ)
    else
      (27642980993167507285378721668367646720000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (568655609002303007013505131463563018240000:ℤ)
    else
      (11120376353822814359375211459731899023360000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-955341423123869051782688620858785870643200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-45856388309945714485569053801221721790873600000:ℤ)
    else
      (-1222837021598552386281841434699245914423296000000:ℤ))
    else
      (if j.val < 59 then
      (-27391549283807573452713248137263108483081830400000:ℤ)
    else
      (-563483299552612939598672533109412517366254796800000:ℤ)))))))
def rowRow19 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (48:ℤ)
    else
      (1280:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (28672:ℤ)
    else
      (589824:ℤ))
    else
      (if j.val < 6 then
      (11534336:ℤ)
    else
      (218103808:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (4026531840:ℤ)
    else
      (73014444032:ℤ))
    else
      (if j.val < 10 then
      (1305670057984:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (192:ℤ)
    else
      (5120:ℤ))
    else
      (if j.val < 14 then
      (114688:ℤ)
    else
      (2359296:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (495452160:ℤ)
    else
      (if j.val < 17 then
      (23781703680:ℤ)
    else
      (634178764800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (14205604331520:ℤ)
    else
      (292229574819840:ℤ))
    else
      (if j.val < 21 then
      (5714711685365760:ℤ)
    else
      (108060002777825280:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1994953897436774400:ℤ)
    else
      (36175164006853509120:ℤ))
    else
      (if j.val < 25 then
      (1981808640:ℤ)
    else
      (95126814720:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2536715059200:ℤ)
    else
      (56822417326080:ℤ))
    else
      (if j.val < 29 then
      (245472842848665600:ℤ)
    else
      (11782696456735948800:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (314205238846291968000:ℤ)
    else
      (if j.val < 32 then
      (7038197350156940083200:ℤ)
    else
      (144785774060371338854400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (2831366248291706182041600:ℤ)
    else
      (53538561785879535078604800:ℤ))
    else
      (if j.val < 36 then
      (988404217585468339912704000:ℤ)
    else
      (981891371394662400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (47130785826943795200:ℤ)
    else
      (1256820955385167872000:ℤ))
    else
      (if j.val < 40 then
      (121620050210711924637696000:ℤ)
    else
      (5837762410114172382609408000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (155673664269711263536250880000:ℤ)
    else
      (3487090079641532303212019712000:ℤ))
    else
      (if j.val < 44 then
      (71734424495482950237504405504000:ℤ)
    else
      (1402806523467222137977863929856000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (26525796080107473154490517946368000:ℤ)
    else
      (if j.val < 47 then
      (486480200842847698550784000:ℤ)
    else
      (23351049640456689530437632000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (60256916576205678199503700623360000:ℤ)
    else
      (2892331995657872553576177629921280000:ℤ))
    else
      (if j.val < 51 then
      (77128853217543268095364736797900800000:ℤ)
    else
      (1727686312072969205336170104272977920000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (35540975562643937938344070716472688640000:ℤ)
    else
      (695023522113925897460950716233243688960000:ℤ))
    else
      (if j.val < 55 then
      (241027666304822712798014802493440000:ℤ)
    else
      (29854419472620907868209019401837058457600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1433012134685803577674032931288178805964800000:ℤ)
    else
      (38213656924954762071307544834351434825728000000:ℤ))
    else
      (if j.val < 59 then
      (855985915118986670397289004289472140096307200000:ℤ)
    else
      (17608853111019154362458516659669141167695462400000:ℤ)))))))
def rowRow20 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (if j.val < 2 then
      (216:ℤ)
    else
      (7776:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (279936:ℤ)
    else
      (10077696:ℤ))
    else
      (if j.val < 6 then
      (362797056:ℤ)
    else
      (13060694016:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ))
    else
      (if j.val < 10 then
      (609359740010496:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (13377208320:ℤ)
    else
      (if j.val < 17 then
      (481579499520:ℤ)
    else
      (17336861982720:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (624127031377920:ℤ)
    else
      (22468573129605120:ℤ))
    else
      (if j.val < 21 then
      (808868632665784320:ℤ)
    else
      (29119270775968235520:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1048293747934856478720:ℤ)
    else
      (37738574925654833233920:ℤ))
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
      (29824950406112870400:ℤ)
    else
      (1073698214620063334400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (38653135726322280038400:ℤ)
    else
      (if j.val < 32 then
      (1391512886147602081382400:ℤ)
    else
      (50094463901313674929766400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1803400700447292297471590400:ℤ)
    else
      (64922425216102522708977254400:ℤ))
    else
      (if j.val < 36 then
      (2337207307779690817523181158400:ℤ)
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
      (66495762452706744795660288000:ℤ)
    else
      (2393847448297442812643770368000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (86178508138707941255175733248000:ℤ)
    else
      (3102426292993485885186326396928000:ℤ))
    else
      (if j.val < 44 then
      (111687346547765491866707750289408000:ℤ)
    else
      (4020744475719557707201479010418688000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (144746801125904077459253244375072768000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (148254611121182045500103917421199360000:ℤ)
    else
      (5337166000362553638003741027163176960000:ℤ))
    else
      (if j.val < 51 then
      (192137976013051930968134676977874370560000:ℤ)
    else
      (6916967136469869514852848371203477340160000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (249010816912915302534702541363325184245760000:ℤ)
    else
      (8964389408864950891249291489079706632847360000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (330538802894773497883101447498576837161779200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (11899396904211845923791652109948766137824051200000:ℤ)
    else
      (428378288551626453256499475958155580961665843200000:ℤ))
    else
      (if j.val < 59 then
      (15421618387858552317233981134493600914619970355200000:ℤ)
    else
      (555178261962907883420423320841769632926318932787200000:ℤ)))))))
def rowRow21 (j : Fin 60) : ℤ :=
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (6:ℤ)
    else
      (if j.val < 17 then
      (216:ℤ)
    else
      (7776:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (279936:ℤ)
    else
      (10077696:ℤ))
    else
      (if j.val < 21 then
      (362797056:ℤ)
    else
      (13060694016:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ))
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
      (26754416640:ℤ)
    else
      (963158999040:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (34673723965440:ℤ)
    else
      (if j.val < 32 then
      (1248254062755840:ℤ)
    else
      (44937146259210240:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1617737265331568640:ℤ)
    else
      (58238541551936471040:ℤ))
    else
      (if j.val < 36 then
      (2096587495869712957440:ℤ)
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
      (89474851218338611200:ℤ)
    else
      (3221094643860190003200:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (115959407178966840115200:ℤ)
    else
      (4174538658442806244147200:ℤ))
    else
      (if j.val < 44 then
      (150283391703941024789299200:ℤ)
    else
      (5410202101341876892414771200:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (194767275648307568126931763200:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (265983049810826979182641152000:ℤ)
    else
      (9575389793189771250575081472000:ℤ))
    else
      (if j.val < 51 then
      (344714032554831765020702932992000:ℤ)
    else
      (12409705171973943540745305587712000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (446749386191061967466831001157632000:ℤ)
    else
      (16082977902878230828805916041674752000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (741273055605910227500519587105996800000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (26685830001812768190018705135815884800000:ℤ)
    else
      (960689880065259654840673384889371852800000:ℤ))
    else
      (if j.val < 59 then
      (34584835682349347574264241856017386700800000:ℤ)
    else
      (1245054084564576512673512706816625921228800000:ℤ)))))))
def rowRow22 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (if j.val < 2 then
      (216:ℤ)
    else
      (7776:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (279936:ℤ)
    else
      (10077696:ℤ))
    else
      (if j.val < 6 then
      (362797056:ℤ)
    else
      (13060694016:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ))
    else
      (if j.val < 10 then
      (609359740010496:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (26754416640:ℤ)
    else
      (if j.val < 17 then
      (963158999040:ℤ)
    else
      (34673723965440:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (1248254062755840:ℤ)
    else
      (44937146259210240:ℤ))
    else
      (if j.val < 21 then
      (1617737265331568640:ℤ)
    else
      (58238541551936471040:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (2096587495869712957440:ℤ)
    else
      (75477149851309666467840:ℤ))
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
      (119299801624451481600:ℤ)
    else
      (4294792858480253337600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (154612542905289120153600:ℤ)
    else
      (if j.val < 32 then
      (5566051544590408325529600:ℤ)
    else
      (200377855605254699719065600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (7213602801789169189886361600:ℤ)
    else
      (259689700864410090835909017600:ℤ))
    else
      (if j.val < 36 then
      (9348829231118763270092724633600:ℤ)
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
      (531966099621653958365282304000:ℤ)
    else
      (19150779586379542501150162944000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (689428065109663530041405865984000:ℤ)
    else
      (24819410343947887081490611175424000:ℤ))
    else
      (if j.val < 44 then
      (893498772382123934933662002315264000:ℤ)
    else
      (32165955805756461657611832083349504000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1157974409007232619674025955000582144000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (2372073777938912728001662678739189760000:ℤ)
    else
      (85394656005800858208059856434610831360000:ℤ))
    else
      (if j.val < 51 then
      (3074207616208830895490154831645989928960000:ℤ)
    else
      (110671474183517912237645573939255637442560000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (3984173070606644840555240661813202947932160000:ℤ)
    else
      (143430230541839214259988663825275306125557760000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (10577241692632751932259246319954458789176934400000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (380780700934779069561332867518360516410369638400000:ℤ)
    else
      (13708105233652046504207983230660978590773306982400000:ℤ))
    else
      (if j.val < 59 then
      (493491788411473674151487396303795229267839051366400000:ℤ)
    else
      (17765704382813052269453546266936628253642205849190400000:ℤ)))))))
def rowRow23 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (if j.val < 2 then
      (216:ℤ)
    else
      (7776:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (279936:ℤ)
    else
      (10077696:ℤ))
    else
      (if j.val < 6 then
      (362797056:ℤ)
    else
      (13060694016:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ))
    else
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (24:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (864:ℤ)
    else
      (31104:ℤ))
    else
      (if j.val < 14 then
      (1119744:ℤ)
    else
      (40310784:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-6688604160:ℤ)
    else
      (if j.val < 17 then
      (-240789749760:ℤ)
    else
      (-8668430991360:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-312063515688960:ℤ)
    else
      (-11234286564802560:ℤ))
    else
      (if j.val < 21 then
      (-404434316332892160:ℤ)
    else
      (-14559635387984117760:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-524146873967428239360:ℤ)
    else
      (-18869287462827416616960:ℤ))
    else
      (if j.val < 25 then
      (-26754416640:ℤ)
    else
      (-963158999040:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-34673723965440:ℤ)
    else
      (-1248254062755840:ℤ))
    else
      (if j.val < 29 then
      (7456237601528217600:ℤ)
    else
      (268424553655015833600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (9663283931580570009600:ℤ)
    else
      (if j.val < 32 then
      (347878221536900520345600:ℤ)
    else
      (12523615975328418732441600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (450850175111823074367897600:ℤ)
    else
      (16230606304025630677244313600:ℤ))
    else
      (if j.val < 36 then
      (584301826944922704380795289600:ℤ)
    else
      (29824950406112870400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1073698214620063334400:ℤ)
    else
      (38653135726322280038400:ℤ))
    else
      (if j.val < 40 then
      (-8311970306588343099457536000:ℤ)
    else
      (-299230931037180351580471296000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-10772313517338492656896966656000:ℤ)
    else
      (-387803286624185735648290799616000:ℤ))
    else
      (if j.val < 44 then
      (-13960918318470686483338468786176000:ℤ)
    else
      (-502593059464944713400184876302336000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-18093350140738009682406655546884096000:ℤ)
    else
      (if j.val < 47 then
      (-33247881226353372397830144000:ℤ)
    else
      (-1196923724148721406321885184000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (9265913195073877843756494838824960000:ℤ)
    else
      (333572875022659602375233814197698560000:ℤ))
    else
      (if j.val < 51 then
      (12008623500815745685508417311117148160000:ℤ)
    else
      (432310446029366844678303023200217333760000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (15563176057057206408418908835207824015360000:ℤ)
    else
      (560274338054059430703080718067481664552960000:ℤ))
    else
      (if j.val < 55 then
      (37063652780295511375025979355299840000:ℤ)
    else
      (-10329337590461671808846920234330526161305600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-371856153256620185118489128435898941807001600000:ℤ)
    else
      (-13386821517238326664265608623692361905052057600000:ℤ))
    else
      (if j.val < 59 then
      (-481925574620579759913561910452925028581874073600000:ℤ)
    else
      (-17349320686340871356888228776305301028947466649600000:ℤ)))))))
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
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (6:ℤ)
    else
      (if j.val < 17 then
      (216:ℤ)
    else
      (7776:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (279936:ℤ)
    else
      (10077696:ℤ))
    else
      (if j.val < 21 then
      (362797056:ℤ)
    else
      (13060694016:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ))
    else
      (if j.val < 25 then
      (24:ℤ)
    else
      (864:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (31104:ℤ)
    else
      (1119744:ℤ))
    else
      (if j.val < 29 then
      (-13377208320:ℤ)
    else
      (-481579499520:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-17336861982720:ℤ)
    else
      (if j.val < 32 then
      (-624127031377920:ℤ)
    else
      (-22468573129605120:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-808868632665784320:ℤ)
    else
      (-29119270775968235520:ℤ))
    else
      (if j.val < 36 then
      (-1048293747934856478720:ℤ)
    else
      (-53508833280:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-1926317998080:ℤ)
    else
      (-69347447930880:ℤ))
    else
      (if j.val < 40 then
      (22368712804584652800:ℤ)
    else
      (805273660965047500800:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (28989851794741710028800:ℤ)
    else
      (1043634664610701561036800:ℤ))
    else
      (if j.val < 44 then
      (37570847925985256197324800:ℤ)
    else
      (1352550525335469223103692800:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (48691818912076892031732940800:ℤ)
    else
      (if j.val < 47 then
      (89474851218338611200:ℤ)
    else
      (3221094643860190003200:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-33247881226353372397830144000:ℤ)
    else
      (-1196923724148721406321885184000:ℤ))
    else
      (if j.val < 51 then
      (-43089254069353970627587866624000:ℤ)
    else
      (-1551213146496742942593163198464000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-55843673273882745933353875144704000:ℤ)
    else
      (-2010372237859778853600739505209344000:ℤ))
    else
      (if j.val < 55 then
      (-132991524905413489591320576000:ℤ)
    else
      (46329565975369389218782474194124800000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1667864375113298011876169070988492800000:ℤ)
    else
      (60043117504078728427542086555585740800000:ℤ))
    else
      (if j.val < 59 then
      (2161552230146834223391515116001086668800000:ℤ)
    else
      (77815880285286032042094544176039120076800000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK13L3D5
