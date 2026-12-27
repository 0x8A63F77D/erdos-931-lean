module
public import Erdos931.Integer.Parameters.K11L3D4.IntegerK11L3D4Shard01Rows1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow50 (j : Fin 55) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (20:ℤ)
    else
      (4000:ℤ)))
    else
      (if j.val < 4 then
      (600000:ℤ)
    else
      (if j.val < 5 then
      (80000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1200000000000:ℤ)
    else
      (if j.val < 8 then
      (140000000000000:ℤ)
    else
      (16000000000000000:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (-18579456000:ℤ)
    else
      (-3715891200000:ℤ))
    else
      (if j.val < 19 then
      (-557383680000000:ℤ)
    else
      (-74317824000000000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (-9289728000000000000:ℤ)
    else
      (if j.val < 22 then
      (-1114767360000000000000:ℤ)
    else
      (-130056192000000000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 41 then
      (if j.val < 34 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (17259809262796800000:ℤ)
    else
      (3451961852559360000000:ℤ)))
    else
      (if j.val < 32 then
      (if j.val < 31 then
      (517794277883904000000000:ℤ)
    else
      (69039237051187200000000000:ℤ))
    else
      (if j.val < 33 then
      (8629904631398400000000000000:ℤ)
    else
      (1035588555767808000000000000000:ℤ))))
    else
      (if j.val < 37 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-16033893338326279127040000000:ℤ))
    else
      (if j.val < 40 then
      (-3206778667665255825408000000000:ℤ)
    else
      (-481016800149788373811200000000000:ℤ)))))
    else
      (if j.val < 48 then
      (if j.val < 44 then
      (if j.val < 42 then
      (-64135573353305116508160000000000000:ℤ)
    else
      (if j.val < 43 then
      (-8016946669163139563520000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 47 then
      (14895050789406310834227904512000000000:ℤ)
    else
      (2979010157881262166845580902400000000000:ℤ))))
    else
      (if j.val < 51 then
      (if j.val < 49 then
      (446851523682189325026837135360000000000000:ℤ)
    else
      (if j.val < 50 then
      (59580203157625243336911618048000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (-13837097037976990913343032292645273600000000000:ℤ))
    else
      (if j.val < 54 then
      (-2767419407595398182668606458529054720000000000000:ℤ)
    else
      (-415112911139309727400290968779358208000000000000000:ℤ)))))))
def rowRow51 (j : Fin 55) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (20:ℤ)
    else
      (4000:ℤ)))
    else
      (if j.val < 4 then
      (600000:ℤ)
    else
      (if j.val < 5 then
      (80000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1200000000000:ℤ)
    else
      (if j.val < 8 then
      (140000000000000:ℤ)
    else
      (16000000000000000:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (80:ℤ))
    else
      (if j.val < 12 then
      (16000:ℤ)
    else
      (2400000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (320000000:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (9289728000:ℤ)
    else
      (1857945600000:ℤ))
    else
      (if j.val < 19 then
      (278691840000000:ℤ)
    else
      (37158912000000000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (4644864000000000000:ℤ)
    else
      (if j.val < 22 then
      (557383680000000000000:ℤ)
    else
      (65028096000000000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (37158912000:ℤ))
    else
      (if j.val < 26 then
      (7431782400000:ℤ)
    else
      (1114767360000000:ℤ))))))
    else
      (if j.val < 41 then
      (if j.val < 34 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (4314952315699200000:ℤ)
    else
      (862990463139840000000:ℤ)))
    else
      (if j.val < 32 then
      (if j.val < 31 then
      (129448569470976000000000:ℤ)
    else
      (17259809262796800000000000:ℤ))
    else
      (if j.val < 33 then
      (2157476157849600000000000000:ℤ)
    else
      (258897138941952000000000000000:ℤ))))
    else
      (if j.val < 37 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (if j.val < 36 then
      (17259809262796800000:ℤ)
    else
      (3451961852559360000000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (2004236667290784890880000000:ℤ))
    else
      (if j.val < 40 then
      (400847333458156978176000000000:ℤ)
    else
      (60127100018723546726400000000000:ℤ)))))
    else
      (if j.val < 48 then
      (if j.val < 44 then
      (if j.val < 42 then
      (8016946669163139563520000000000000:ℤ)
    else
      (if j.val < 43 then
      (1002118333645392445440000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 46 then
      (if j.val < 45 then
      (8016946669163139563520000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 47 then
      (930940674337894427139244032000000000:ℤ)
    else
      (186188134867578885427848806400000000000:ℤ))))
    else
      (if j.val < 51 then
      (if j.val < 49 then
      (27928220230136832814177320960000000000000:ℤ)
    else
      (if j.val < 50 then
      (3723762697351577708556976128000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (432409282436780966041969759145164800000000000:ℤ))
    else
      (if j.val < 54 then
      (86481856487356193208393951829032960000000000000:ℤ)
    else
      (12972278473103428981259092774354944000000000000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK11L3D4
