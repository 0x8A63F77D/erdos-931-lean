module
public import Erdos931.Integer.Parameters.K13L4D4.IntegerK13L4D4Shard01Rows1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L4D4
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow50 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (1000:ℤ))
    else
      (if j.val < 3 then
      (100000:ℤ)
    else
      (10000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 7 then
      (10000000000000:ℤ)
    else
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 12 then
      (1000:ℤ)
    else
      (if j.val < 13 then
      (100000:ℤ)
    else
      (10000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 17 then
      (10:ℤ)
    else
      (if j.val < 18 then
      (1000:ℤ)
    else
      (102187008000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (10218700800000:ℤ)
    else
      (1021870080000000:ℤ))
    else
      (if j.val < 22 then
      (102187008000000000:ℤ)
    else
      (if j.val < 23 then
      (10218700800000000000:ℤ)
    else
      (1021870080000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (102187008000000000000000:ℤ)
    else
      (10218700800000000000000000:ℤ))
    else
      (if j.val < 27 then
      (102187008000:ℤ)
    else
      (if j.val < 28 then
      (10218700800000:ℤ)
    else
      (1021870080000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (102187008000000000:ℤ)
    else
      (1044218460399206400000:ℤ))
    else
      (if j.val < 32 then
      (104421846039920640000000:ℤ)
    else
      (if j.val < 33 then
      (10442184603992064000000000:ℤ)
    else
      (1044218460399206400000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (104421846039920640000000000000:ℤ)
    else
      (10442184603992064000000000000000:ℤ))
    else
      (if j.val < 37 then
      (1044218460399206400000000000000000:ℤ)
    else
      (if j.val < 38 then
      (104421846039920640000000000000000000:ℤ)
    else
      (10442184603992064000000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1044218460399206400000000000000000000000:ℤ)
    else
      (1044218460399206400000:ℤ))
    else
      (if j.val < 42 then
      (104421846039920640000000:ℤ)
    else
      (10442184603992064000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1044218460399206400000000000:ℤ)
    else
      (104421846039920640000000000000:ℤ))
    else
      (if j.val < 46 then
      (10442184603992064000000000000000:ℤ)
    else
      (if j.val < 47 then
      (1044218460399206400000:ℤ)
    else
      (104421846039920640000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (10670556016656138759045120000000:ℤ)
    else
      (1067055601665613875904512000000000:ℤ))
    else
      (if j.val < 51 then
      (106705560166561387590451200000000000:ℤ)
    else
      (if j.val < 52 then
      (10670556016656138759045120000000000000:ℤ)
    else
      (1067055601665613875904512000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (106705560166561387590451200000000000000000:ℤ)
    else
      (10670556016656138759045120000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (1067055601665613875904512000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (10670556016656138759045120000000:ℤ)
    else
      (1067055601665613875904512000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (106705560166561387590451200000000000:ℤ)
    else
      (10670556016656138759045120000000000000:ℤ))
    else
      (if j.val < 61 then
      (109039219303848898461965374980096000000000:ℤ)
    else
      (if j.val < 62 then
      (10903921930384889846196537498009600000000000:ℤ)
    else
      (1090392193038488984619653749800960000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (109039219303848898461965374980096000000000000000:ℤ)
    else
      (10903921930384889846196537498009600000000000000000:ℤ))
    else
      (if j.val < 66 then
      (1090392193038488984619653749800960000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (109039219303848898461965374980096000000000000000000000:ℤ)
    else
      (10903921930384889846196537498009600000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1090392193038488984619653749800960000000000000000000000000:ℤ)
    else
      (109039219303848898461965374980096000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (109039219303848898461965374980096000000000:ℤ)
    else
      (if j.val < 72 then
      (10903921930384889846196537498009600000000000:ℤ)
    else
      (1090392193038488984619653749800960000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (109039219303848898461965374980096000000000000000:ℤ)
    else
      (10903921930384889846196537498009600000000000000000:ℤ))
    else
      (if j.val < 76 then
      (1090392193038488984619653749800960000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (109039219303848898461965374980096000000000:ℤ)
    else
      (10903921930384889846196537498009600000000000:ℤ))))))))
def rowRow51 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (10:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1000:ℤ)
    else
      (100000:ℤ))
    else
      (if j.val < 22 then
      (10000000:ℤ)
    else
      (if j.val < 23 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (10000000000000:ℤ)
    else
      (1000000000000000:ℤ))
    else
      (if j.val < 27 then
      (10:ℤ)
    else
      (if j.val < 28 then
      (1000:ℤ)
    else
      (100000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (10000000:ℤ)
    else
      (204374016000:ℤ))
    else
      (if j.val < 32 then
      (20437401600000:ℤ)
    else
      (if j.val < 33 then
      (2043740160000000:ℤ)
    else
      (204374016000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (20437401600000000000:ℤ)
    else
      (2043740160000000000000:ℤ))
    else
      (if j.val < 37 then
      (204374016000000000000000:ℤ)
    else
      (if j.val < 38 then
      (20437401600000000000000000:ℤ)
    else
      (2043740160000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (204374016000000000000000000000:ℤ)
    else
      (204374016000:ℤ))
    else
      (if j.val < 42 then
      (20437401600000:ℤ)
    else
      (2043740160000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (204374016000000000:ℤ)
    else
      (20437401600000000000:ℤ))
    else
      (if j.val < 46 then
      (2043740160000000000000:ℤ)
    else
      (if j.val < 47 then
      (204374016000:ℤ)
    else
      (20437401600000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (3132655381197619200000:ℤ)
    else
      (313265538119761920000000:ℤ))
    else
      (if j.val < 51 then
      (31326553811976192000000000:ℤ)
    else
      (if j.val < 52 then
      (3132655381197619200000000000:ℤ)
    else
      (313265538119761920000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (31326553811976192000000000000000:ℤ)
    else
      (3132655381197619200000000000000000:ℤ))
    else
      (if j.val < 56 then
      (313265538119761920000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (3132655381197619200000:ℤ)
    else
      (313265538119761920000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (31326553811976192000000000:ℤ)
    else
      (3132655381197619200000000000:ℤ))
    else
      (if j.val < 61 then
      (42682224066624555036180480000000:ℤ)
    else
      (if j.val < 62 then
      (4268222406662455503618048000000000:ℤ)
    else
      (426822240666245550361804800000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (42682224066624555036180480000000000000:ℤ)
    else
      (4268222406662455503618048000000000000000:ℤ))
    else
      (if j.val < 66 then
      (426822240666245550361804800000000000000000:ℤ)
    else
      (if j.val < 67 then
      (42682224066624555036180480000000000000000000:ℤ)
    else
      (4268222406662455503618048000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (426822240666245550361804800000000000000000000000:ℤ)
    else
      (42682224066624555036180480000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (42682224066624555036180480000000:ℤ)
    else
      (if j.val < 72 then
      (4268222406662455503618048000000000:ℤ)
    else
      (426822240666245550361804800000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (42682224066624555036180480000000000000:ℤ)
    else
      (4268222406662455503618048000000000000000:ℤ))
    else
      (if j.val < 76 then
      (426822240666245550361804800000000000000000:ℤ)
    else
      (if j.val < 77 then
      (42682224066624555036180480000000:ℤ)
    else
      (4268222406662455503618048000000000:ℤ))))))))
def rowRow52 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (1000:ℤ))
    else
      (if j.val < 3 then
      (100000:ℤ)
    else
      (10000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 7 then
      (10000000000000:ℤ)
    else
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 12 then
      (1000:ℤ)
    else
      (if j.val < 13 then
      (100000:ℤ)
    else
      (10000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 17 then
      (10:ℤ)
    else
      (if j.val < 18 then
      (1000:ℤ)
    else
      (204374016000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (20437401600000:ℤ)
    else
      (2043740160000000:ℤ))
    else
      (if j.val < 22 then
      (204374016000000000:ℤ)
    else
      (if j.val < 23 then
      (20437401600000000000:ℤ)
    else
      (2043740160000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (204374016000000000000000:ℤ)
    else
      (20437401600000000000000000:ℤ))
    else
      (if j.val < 27 then
      (204374016000:ℤ)
    else
      (if j.val < 28 then
      (20437401600000:ℤ)
    else
      (2043740160000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (204374016000000000:ℤ)
    else
      (4176873841596825600000:ℤ))
    else
      (if j.val < 32 then
      (417687384159682560000000:ℤ)
    else
      (if j.val < 33 then
      (41768738415968256000000000:ℤ)
    else
      (4176873841596825600000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (417687384159682560000000000000:ℤ)
    else
      (41768738415968256000000000000000:ℤ))
    else
      (if j.val < 37 then
      (4176873841596825600000000000000000:ℤ)
    else
      (if j.val < 38 then
      (417687384159682560000000000000000000:ℤ)
    else
      (41768738415968256000000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (4176873841596825600000000000000000000000:ℤ)
    else
      (4176873841596825600000:ℤ))
    else
      (if j.val < 42 then
      (417687384159682560000000:ℤ)
    else
      (41768738415968256000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4176873841596825600000000000:ℤ)
    else
      (417687384159682560000000000000:ℤ))
    else
      (if j.val < 46 then
      (41768738415968256000000000000000:ℤ)
    else
      (if j.val < 47 then
      (4176873841596825600000:ℤ)
    else
      (417687384159682560000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (85364448133249110072360960000000:ℤ)
    else
      (8536444813324911007236096000000000:ℤ))
    else
      (if j.val < 51 then
      (853644481332491100723609600000000000:ℤ)
    else
      (if j.val < 52 then
      (85364448133249110072360960000000000000:ℤ)
    else
      (8536444813324911007236096000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (853644481332491100723609600000000000000000:ℤ)
    else
      (85364448133249110072360960000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (8536444813324911007236096000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (85364448133249110072360960000000:ℤ)
    else
      (8536444813324911007236096000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (853644481332491100723609600000000000:ℤ)
    else
      (85364448133249110072360960000000000000:ℤ))
    else
      (if j.val < 61 then
      (1744627508861582375391445999681536000000000:ℤ)
    else
      (if j.val < 62 then
      (174462750886158237539144599968153600000000000:ℤ)
    else
      (17446275088615823753914459996815360000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1744627508861582375391445999681536000000000000000:ℤ)
    else
      (174462750886158237539144599968153600000000000000000:ℤ))
    else
      (if j.val < 66 then
      (17446275088615823753914459996815360000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (1744627508861582375391445999681536000000000000000000000:ℤ)
    else
      (174462750886158237539144599968153600000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (17446275088615823753914459996815360000000000000000000000000:ℤ)
    else
      (1744627508861582375391445999681536000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (1744627508861582375391445999681536000000000:ℤ)
    else
      (if j.val < 72 then
      (174462750886158237539144599968153600000000000:ℤ)
    else
      (17446275088615823753914459996815360000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1744627508861582375391445999681536000000000000000:ℤ)
    else
      (174462750886158237539144599968153600000000000000000:ℤ))
    else
      (if j.val < 76 then
      (17446275088615823753914459996815360000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (1744627508861582375391445999681536000000000:ℤ)
    else
      (174462750886158237539144599968153600000000000:ℤ))))))))
def rowRow53 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (1000:ℤ))
    else
      (if j.val < 3 then
      (100000:ℤ)
    else
      (10000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 7 then
      (10000000000000:ℤ)
    else
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 12 then
      (1000:ℤ)
    else
      (if j.val < 13 then
      (100000:ℤ)
    else
      (10000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 17 then
      (10:ℤ)
    else
      (if j.val < 18 then
      (1000:ℤ)
    else
      (51093504000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (5109350400000:ℤ)
    else
      (510935040000000:ℤ))
    else
      (if j.val < 22 then
      (51093504000000000:ℤ)
    else
      (if j.val < 23 then
      (5109350400000000000:ℤ)
    else
      (510935040000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (51093504000000000000000:ℤ)
    else
      (5109350400000000000000000:ℤ))
    else
      (if j.val < 27 then
      (51093504000:ℤ)
    else
      (if j.val < 28 then
      (5109350400000:ℤ)
    else
      (510935040000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (51093504000000000:ℤ)
    else
      (261054615099801600000:ℤ))
    else
      (if j.val < 32 then
      (26105461509980160000000:ℤ)
    else
      (if j.val < 33 then
      (2610546150998016000000000:ℤ)
    else
      (261054615099801600000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (26105461509980160000000000000:ℤ)
    else
      (2610546150998016000000000000000:ℤ))
    else
      (if j.val < 37 then
      (261054615099801600000000000000000:ℤ)
    else
      (if j.val < 38 then
      (26105461509980160000000000000000000:ℤ)
    else
      (2610546150998016000000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (261054615099801600000000000000000000000:ℤ)
    else
      (261054615099801600000:ℤ))
    else
      (if j.val < 42 then
      (26105461509980160000000:ℤ)
    else
      (2610546150998016000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (261054615099801600000000000:ℤ)
    else
      (26105461509980160000000000000:ℤ))
    else
      (if j.val < 46 then
      (2610546150998016000000000000000:ℤ)
    else
      (if j.val < 47 then
      (261054615099801600000:ℤ)
    else
      (26105461509980160000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1333819502082017344880640000000:ℤ)
    else
      (133381950208201734488064000000000:ℤ))
    else
      (if j.val < 51 then
      (13338195020820173448806400000000000:ℤ)
    else
      (if j.val < 52 then
      (1333819502082017344880640000000000000:ℤ)
    else
      (133381950208201734488064000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (13338195020820173448806400000000000000000:ℤ)
    else
      (1333819502082017344880640000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (133381950208201734488064000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (1333819502082017344880640000000:ℤ)
    else
      (133381950208201734488064000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (13338195020820173448806400000000000:ℤ)
    else
      (1333819502082017344880640000000000000:ℤ))
    else
      (if j.val < 61 then
      (6814951206490556153872835936256000000000:ℤ)
    else
      (if j.val < 62 then
      (681495120649055615387283593625600000000000:ℤ)
    else
      (68149512064905561538728359362560000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (6814951206490556153872835936256000000000000000:ℤ)
    else
      (681495120649055615387283593625600000000000000000:ℤ))
    else
      (if j.val < 66 then
      (68149512064905561538728359362560000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (6814951206490556153872835936256000000000000000000000:ℤ)
    else
      (681495120649055615387283593625600000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (68149512064905561538728359362560000000000000000000000000:ℤ)
    else
      (6814951206490556153872835936256000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (6814951206490556153872835936256000000000:ℤ)
    else
      (if j.val < 72 then
      (681495120649055615387283593625600000000000:ℤ)
    else
      (68149512064905561538728359362560000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (6814951206490556153872835936256000000000000000:ℤ)
    else
      (681495120649055615387283593625600000000000000000:ℤ))
    else
      (if j.val < 76 then
      (68149512064905561538728359362560000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (6814951206490556153872835936256000000000:ℤ)
    else
      (681495120649055615387283593625600000000000:ℤ))))))))
def rowRow54 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (20:ℤ))
    else
      (if j.val < 12 then
      (2000:ℤ)
    else
      (if j.val < 13 then
      (200000:ℤ)
    else
      (20000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (2000000000:ℤ)
    else
      (200000000000:ℤ))
    else
      (if j.val < 17 then
      (40:ℤ)
    else
      (if j.val < 18 then
      (4000:ℤ)
    else
      (102187008000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (10218700800000:ℤ)
    else
      (1021870080000000:ℤ))
    else
      (if j.val < 22 then
      (102187008000000000:ℤ)
    else
      (if j.val < 23 then
      (10218700800000000000:ℤ)
    else
      (1021870080000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (102187008000000000000000:ℤ)
    else
      (10218700800000000000000000:ℤ))
    else
      (if j.val < 27 then
      (306561024000:ℤ)
    else
      (if j.val < 28 then
      (30656102400000:ℤ)
    else
      (3065610240000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (306561024000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (2088436920798412800000:ℤ))
    else
      (if j.val < 42 then
      (208843692079841280000000:ℤ)
    else
      (20884369207984128000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2088436920798412800000000000:ℤ)
    else
      (208843692079841280000000000000:ℤ))
    else
      (if j.val < 46 then
      (20884369207984128000000000000000:ℤ)
    else
      (if j.val < 47 then
      (4176873841596825600000:ℤ)
    else
      (417687384159682560000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (10670556016656138759045120000000:ℤ)
    else
      (1067055601665613875904512000000000:ℤ))
    else
      (if j.val < 51 then
      (106705560166561387590451200000000000:ℤ)
    else
      (if j.val < 52 then
      (10670556016656138759045120000000000000:ℤ)
    else
      (1067055601665613875904512000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (106705560166561387590451200000000000000000:ℤ)
    else
      (10670556016656138759045120000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (1067055601665613875904512000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (32011668049968416277135360000000:ℤ)
    else
      (3201166804996841627713536000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (320116680499684162771353600000000000:ℤ)
    else
      (32011668049968416277135360000000000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (218078438607697796923930749960192000000000:ℤ)
    else
      (if j.val < 72 then
      (21807843860769779692393074996019200000000000:ℤ)
    else
      (2180784386076977969239307499601920000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (218078438607697796923930749960192000000000000000:ℤ)
    else
      (21807843860769779692393074996019200000000000000000:ℤ))
    else
      (if j.val < 76 then
      (2180784386076977969239307499601920000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (436156877215395593847861499920384000000000:ℤ)
    else
      (43615687721539559384786149992038400000000000:ℤ))))))))
def rowRow55 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (1000:ℤ))
    else
      (if j.val < 3 then
      (100000:ℤ)
    else
      (10000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 7 then
      (10000000000000:ℤ)
    else
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (90:ℤ))
    else
      (if j.val < 12 then
      (9000:ℤ)
    else
      (if j.val < 13 then
      (900000:ℤ)
    else
      (90000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (9000000000:ℤ)
    else
      (900000000000:ℤ))
    else
      (if j.val < 17 then
      (810:ℤ)
    else
      (if j.val < 18 then
      (81000:ℤ)
    else
      (-102187008000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-10218700800000:ℤ)
    else
      (-1021870080000000:ℤ))
    else
      (if j.val < 22 then
      (-102187008000000000:ℤ)
    else
      (if j.val < 23 then
      (-10218700800000000000:ℤ)
    else
      (-1021870080000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-102187008000000000000000:ℤ)
    else
      (-10218700800000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-919683072000:ℤ)
    else
      (if j.val < 28 then
      (-91968307200000:ℤ)
    else
      (-9196830720000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-919683072000000000:ℤ)
    else
      (116024273377689600000:ℤ))
    else
      (if j.val < 32 then
      (11602427337768960000000:ℤ)
    else
      (if j.val < 33 then
      (1160242733776896000000000:ℤ)
    else
      (116024273377689600000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (11602427337768960000000000000:ℤ)
    else
      (1160242733776896000000000000000:ℤ))
    else
      (if j.val < 37 then
      (116024273377689600000000000000000:ℤ)
    else
      (if j.val < 38 then
      (11602427337768960000000000000000000:ℤ)
    else
      (1160242733776896000000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (116024273377689600000000000000000000000:ℤ)
    else
      (1044218460399206400000:ℤ))
    else
      (if j.val < 42 then
      (104421846039920640000000:ℤ)
    else
      (10442184603992064000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1044218460399206400000000000:ℤ)
    else
      (104421846039920640000000000000:ℤ))
    else
      (if j.val < 46 then
      (10442184603992064000000000000000:ℤ)
    else
      (if j.val < 47 then
      (9397966143592857600000:ℤ)
    else
      (939796614359285760000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-1185617335184015417671680000000:ℤ)
    else
      (-118561733518401541767168000000000:ℤ))
    else
      (if j.val < 51 then
      (-11856173351840154176716800000000000:ℤ)
    else
      (if j.val < 52 then
      (-1185617335184015417671680000000000000:ℤ)
    else
      (-118561733518401541767168000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-11856173351840154176716800000000000000000:ℤ)
    else
      (-1185617335184015417671680000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-118561733518401541767168000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-10670556016656138759045120000000:ℤ)
    else
      (-1067055601665613875904512000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-106705560166561387590451200000000000:ℤ)
    else
      (-10670556016656138759045120000000000000:ℤ))
    else
      (if j.val < 61 then
      (1346163201282085166197103394816000000000:ℤ)
    else
      (if j.val < 62 then
      (134616320128208516619710339481600000000000:ℤ)
    else
      (13461632012820851661971033948160000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1346163201282085166197103394816000000000000000:ℤ)
    else
      (134616320128208516619710339481600000000000000000:ℤ))
    else
      (if j.val < 66 then
      (13461632012820851661971033948160000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (1346163201282085166197103394816000000000000000000000:ℤ)
    else
      (134616320128208516619710339481600000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (13461632012820851661971033948160000000000000000000000000:ℤ)
    else
      (1346163201282085166197103394816000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (12115468811538766495773930553344000000000:ℤ)
    else
      (if j.val < 72 then
      (1211546881153876649577393055334400000000000:ℤ)
    else
      (121154688115387664957739305533440000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (12115468811538766495773930553344000000000000000:ℤ)
    else
      (1211546881153876649577393055334400000000000000000:ℤ))
    else
      (if j.val < 76 then
      (121154688115387664957739305533440000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (109039219303848898461965374980096000000000:ℤ)
    else
      (10903921930384889846196537498009600000000000:ℤ))))))))
def rowRow56 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (30:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (3000:ℤ)
    else
      (300000:ℤ))
    else
      (if j.val < 22 then
      (30000000:ℤ)
    else
      (if j.val < 23 then
      (3000000000:ℤ)
    else
      (300000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (30000000000000:ℤ)
    else
      (3000000000000000:ℤ))
    else
      (if j.val < 27 then
      (270:ℤ)
    else
      (if j.val < 28 then
      (27000:ℤ)
    else
      (2700000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (270000000:ℤ)
    else
      (-68124672000:ℤ))
    else
      (if j.val < 32 then
      (-6812467200000:ℤ)
    else
      (if j.val < 33 then
      (-681246720000000:ℤ)
    else
      (-68124672000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-6812467200000000000:ℤ)
    else
      (-681246720000000000000:ℤ))
    else
      (if j.val < 37 then
      (-68124672000000000000000:ℤ)
    else
      (if j.val < 38 then
      (-6812467200000000000000000:ℤ)
    else
      (-681246720000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-68124672000000000000000000000:ℤ)
    else
      (-613122048000:ℤ))
    else
      (if j.val < 42 then
      (-61312204800000:ℤ)
    else
      (-6131220480000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-613122048000000000:ℤ)
    else
      (-61312204800000000000:ℤ))
    else
      (if j.val < 46 then
      (-6131220480000000000000:ℤ)
    else
      (if j.val < 47 then
      (-5518098432000:ℤ)
    else
      (-551809843200000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1044218460399206400000:ℤ)
    else
      (104421846039920640000000:ℤ))
    else
      (if j.val < 51 then
      (10442184603992064000000000:ℤ)
    else
      (if j.val < 52 then
      (1044218460399206400000000000:ℤ)
    else
      (104421846039920640000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (10442184603992064000000000000000:ℤ)
    else
      (1044218460399206400000000000000000:ℤ))
    else
      (if j.val < 56 then
      (104421846039920640000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (9397966143592857600000:ℤ)
    else
      (939796614359285760000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (93979661435928576000000000:ℤ)
    else
      (9397966143592857600000000000:ℤ))
    else
      (if j.val < 61 then
      (-1580823113578687223562240000000:ℤ)
    else
      (if j.val < 62 then
      (-158082311357868722356224000000000:ℤ)
    else
      (-15808231135786872235622400000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-1580823113578687223562240000000000000:ℤ)
    else
      (-158082311357868722356224000000000000000:ℤ))
    else
      (if j.val < 66 then
      (-15808231135786872235622400000000000000000:ℤ)
    else
      (if j.val < 67 then
      (-1580823113578687223562240000000000000000000:ℤ)
    else
      (-158082311357868722356224000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-15808231135786872235622400000000000000000000000:ℤ)
    else
      (-1580823113578687223562240000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (-14227408022208185012060160000000:ℤ)
    else
      (if j.val < 72 then
      (-1422740802220818501206016000000000:ℤ)
    else
      (-142274080222081850120601600000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-14227408022208185012060160000000000000:ℤ)
    else
      (-1422740802220818501206016000000000000000:ℤ))
    else
      (if j.val < 76 then
      (-142274080222081850120601600000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-128046672199873665108541440000000:ℤ)
    else
      (-12804667219987366510854144000000000:ℤ))))))))
def rowRow57 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (1000:ℤ))
    else
      (if j.val < 3 then
      (100000:ℤ)
    else
      (10000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 7 then
      (10000000000000:ℤ)
    else
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (90:ℤ))
    else
      (if j.val < 12 then
      (9000:ℤ)
    else
      (if j.val < 13 then
      (900000:ℤ)
    else
      (90000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (9000000000:ℤ)
    else
      (900000000000:ℤ))
    else
      (if j.val < 17 then
      (810:ℤ)
    else
      (if j.val < 18 then
      (81000:ℤ)
    else
      (-204374016000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-20437401600000:ℤ)
    else
      (-2043740160000000:ℤ))
    else
      (if j.val < 22 then
      (-204374016000000000:ℤ)
    else
      (if j.val < 23 then
      (-20437401600000000000:ℤ)
    else
      (-2043740160000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-204374016000000000000000:ℤ)
    else
      (-20437401600000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-1839366144000:ℤ)
    else
      (if j.val < 28 then
      (-183936614400000:ℤ)
    else
      (-18393661440000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1839366144000000000:ℤ)
    else
      (464097093510758400000:ℤ))
    else
      (if j.val < 32 then
      (46409709351075840000000:ℤ)
    else
      (if j.val < 33 then
      (4640970935107584000000000:ℤ)
    else
      (464097093510758400000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (46409709351075840000000000000:ℤ)
    else
      (4640970935107584000000000000000:ℤ))
    else
      (if j.val < 37 then
      (464097093510758400000000000000000:ℤ)
    else
      (if j.val < 38 then
      (46409709351075840000000000000000000:ℤ)
    else
      (4640970935107584000000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (464097093510758400000000000000000000000:ℤ)
    else
      (4176873841596825600000:ℤ))
    else
      (if j.val < 42 then
      (417687384159682560000000:ℤ)
    else
      (41768738415968256000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4176873841596825600000000000:ℤ)
    else
      (417687384159682560000000000000:ℤ))
    else
      (if j.val < 46 then
      (41768738415968256000000000000000:ℤ)
    else
      (if j.val < 47 then
      (37591864574371430400000:ℤ)
    else
      (3759186457437143040000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-9484938681472123341373440000000:ℤ)
    else
      (-948493868147212334137344000000000:ℤ))
    else
      (if j.val < 51 then
      (-94849386814721233413734400000000000:ℤ)
    else
      (if j.val < 52 then
      (-9484938681472123341373440000000000000:ℤ)
    else
      (-948493868147212334137344000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-94849386814721233413734400000000000000000:ℤ)
    else
      (-9484938681472123341373440000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-948493868147212334137344000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-85364448133249110072360960000000:ℤ)
    else
      (-8536444813324911007236096000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-853644481332491100723609600000000000:ℤ)
    else
      (-85364448133249110072360960000000000000:ℤ))
    else
      (if j.val < 61 then
      (21538611220513362659153654317056000000000:ℤ)
    else
      (if j.val < 62 then
      (2153861122051336265915365431705600000000000:ℤ)
    else
      (215386112205133626591536543170560000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (21538611220513362659153654317056000000000000000:ℤ)
    else
      (2153861122051336265915365431705600000000000000000:ℤ))
    else
      (if j.val < 66 then
      (215386112205133626591536543170560000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (21538611220513362659153654317056000000000000000000000:ℤ)
    else
      (2153861122051336265915365431705600000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (215386112205133626591536543170560000000000000000000000000:ℤ)
    else
      (21538611220513362659153654317056000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (193847500984620263932382888853504000000000:ℤ)
    else
      (if j.val < 72 then
      (19384750098462026393238288885350400000000000:ℤ)
    else
      (1938475009846202639323828888535040000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (193847500984620263932382888853504000000000000000:ℤ)
    else
      (19384750098462026393238288885350400000000000000000:ℤ))
    else
      (if j.val < 76 then
      (1938475009846202639323828888535040000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (1744627508861582375391445999681536000000000:ℤ)
    else
      (174462750886158237539144599968153600000000000:ℤ))))))))
def rowRow58 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (1000:ℤ))
    else
      (if j.val < 3 then
      (100000:ℤ)
    else
      (10000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1000000000:ℤ)
    else
      (100000000000:ℤ))
    else
      (if j.val < 7 then
      (10000000000000:ℤ)
    else
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (90:ℤ))
    else
      (if j.val < 12 then
      (9000:ℤ)
    else
      (if j.val < 13 then
      (900000:ℤ)
    else
      (90000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (9000000000:ℤ)
    else
      (900000000000:ℤ))
    else
      (if j.val < 17 then
      (810:ℤ)
    else
      (if j.val < 18 then
      (81000:ℤ)
    else
      (-51093504000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-5109350400000:ℤ)
    else
      (-510935040000000:ℤ))
    else
      (if j.val < 22 then
      (-51093504000000000:ℤ)
    else
      (if j.val < 23 then
      (-5109350400000000000:ℤ)
    else
      (-510935040000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-51093504000000000000000:ℤ)
    else
      (-5109350400000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-459841536000:ℤ)
    else
      (if j.val < 28 then
      (-45984153600000:ℤ)
    else
      (-4598415360000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-459841536000000000:ℤ)
    else
      (29006068344422400000:ℤ))
    else
      (if j.val < 32 then
      (2900606834442240000000:ℤ)
    else
      (if j.val < 33 then
      (290060683444224000000000:ℤ)
    else
      (29006068344422400000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (2900606834442240000000000000:ℤ)
    else
      (290060683444224000000000000000:ℤ))
    else
      (if j.val < 37 then
      (29006068344422400000000000000000:ℤ)
    else
      (if j.val < 38 then
      (2900606834442240000000000000000000:ℤ)
    else
      (290060683444224000000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (29006068344422400000000000000000000000:ℤ)
    else
      (261054615099801600000:ℤ))
    else
      (if j.val < 42 then
      (26105461509980160000000:ℤ)
    else
      (2610546150998016000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (261054615099801600000000000:ℤ)
    else
      (26105461509980160000000000000:ℤ))
    else
      (if j.val < 46 then
      (2610546150998016000000000000000:ℤ)
    else
      (if j.val < 47 then
      (2349491535898214400000:ℤ)
    else
      (234949153589821440000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-148202166898001927208960000000:ℤ)
    else
      (-14820216689800192720896000000000:ℤ))
    else
      (if j.val < 51 then
      (-1482021668980019272089600000000000:ℤ)
    else
      (if j.val < 52 then
      (-148202166898001927208960000000000000:ℤ)
    else
      (-14820216689800192720896000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1482021668980019272089600000000000000000:ℤ)
    else
      (-148202166898001927208960000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-14820216689800192720896000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-1333819502082017344880640000000:ℤ)
    else
      (-133381950208201734488064000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-13338195020820173448806400000000000:ℤ)
    else
      (-1333819502082017344880640000000000000:ℤ))
    else
      (if j.val < 61 then
      (84135200080130322887318962176000000000:ℤ)
    else
      (if j.val < 62 then
      (8413520008013032288731896217600000000000:ℤ)
    else
      (841352000801303228873189621760000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (84135200080130322887318962176000000000000000:ℤ)
    else
      (8413520008013032288731896217600000000000000000:ℤ))
    else
      (if j.val < 66 then
      (841352000801303228873189621760000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (84135200080130322887318962176000000000000000000000:ℤ)
    else
      (8413520008013032288731896217600000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (841352000801303228873189621760000000000000000000000000:ℤ)
    else
      (84135200080130322887318962176000000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (757216800721172905985870659584000000000:ℤ)
    else
      (if j.val < 72 then
      (75721680072117290598587065958400000000000:ℤ)
    else
      (7572168007211729059858706595840000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (757216800721172905985870659584000000000000000:ℤ)
    else
      (75721680072117290598587065958400000000000000000:ℤ))
    else
      (if j.val < 76 then
      (7572168007211729059858706595840000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (6814951206490556153872835936256000000000:ℤ)
    else
      (681495120649055615387283593625600000000000:ℤ))))))))
def rowRow59 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (60:ℤ))
    else
      (if j.val < 12 then
      (6000:ℤ)
    else
      (if j.val < 13 then
      (600000:ℤ)
    else
      (60000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (6000000000:ℤ)
    else
      (600000000000:ℤ))
    else
      (if j.val < 17 then
      (1080:ℤ)
    else
      (if j.val < 18 then
      (108000:ℤ)
    else
      (-34062336000:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-3406233600000:ℤ)
    else
      (-340623360000000:ℤ))
    else
      (if j.val < 22 then
      (-34062336000000000:ℤ)
    else
      (if j.val < 23 then
      (-3406233600000000000:ℤ)
    else
      (-340623360000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-34062336000000000000000:ℤ)
    else
      (-3406233600000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-919683072000:ℤ)
    else
      (if j.val < 28 then
      (-91968307200000:ℤ)
    else
      (-9196830720000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-919683072000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (696145640266137600000:ℤ))
    else
      (if j.val < 42 then
      (69614564026613760000000:ℤ)
    else
      (6961456402661376000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (696145640266137600000000000:ℤ)
    else
      (69614564026613760000000000000:ℤ))
    else
      (if j.val < 46 then
      (6961456402661376000000000000000:ℤ)
    else
      (if j.val < 47 then
      (12530621524790476800000:ℤ)
    else
      (1253062152479047680000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-395205778394671805890560000000:ℤ)
    else
      (-39520577839467180589056000000000:ℤ))
    else
      (if j.val < 51 then
      (-3952057783946718058905600000000000:ℤ)
    else
      (if j.val < 52 then
      (-395205778394671805890560000000000000:ℤ)
    else
      (-39520577839467180589056000000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-3952057783946718058905600000000000000000:ℤ)
    else
      (-395205778394671805890560000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-39520577839467180589056000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-10670556016656138759045120000000:ℤ)
    else
      (-1067055601665613875904512000000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-106705560166561387590451200000000000:ℤ)
    else
      (-10670556016656138759045120000000000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (8076979207692510997182620368896000000000:ℤ)
    else
      (if j.val < 72 then
      (807697920769251099718262036889600000000000:ℤ)
    else
      (80769792076925109971826203688960000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (8076979207692510997182620368896000000000000000:ℤ)
    else
      (807697920769251099718262036889600000000000000000:ℤ))
    else
      (if j.val < 76 then
      (80769792076925109971826203688960000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (145385625738465197949287166640128000000000:ℤ)
    else
      (14538562573846519794928716664012800000000000:ℤ))))))))
def rowRow60 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (300:ℤ))
    else
      (if j.val < 3 then
      (50000:ℤ)
    else
      (7000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (900000000:ℤ)
    else
      (110000000000:ℤ))
    else
      (if j.val < 7 then
      (13000000000000:ℤ)
    else
      (if j.val < 8 then
      (1500000000000000:ℤ)
    else
      (170000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (19000000000000000000:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (300:ℤ)
    else
      (if j.val < 13 then
      (50000:ℤ)
    else
      (7000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (900000000:ℤ)
    else
      (110000000000:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (300:ℤ)
    else
      (10218700800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (3065610240000:ℤ)
    else
      (510935040000000:ℤ))
    else
      (if j.val < 22 then
      (71530905600000000:ℤ)
    else
      (if j.val < 23 then
      (9196830720000000000:ℤ)
    else
      (1124057088000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (132843110400000000000000:ℤ)
    else
      (15328051200000000000000000:ℤ))
    else
      (if j.val < 27 then
      (10218700800:ℤ)
    else
      (if j.val < 28 then
      (3065610240000:ℤ)
    else
      (510935040000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (71530905600000000:ℤ)
    else
      (104421846039920640000:ℤ))
    else
      (if j.val < 32 then
      (31326553811976192000000:ℤ)
    else
      (if j.val < 33 then
      (5221092301996032000000000:ℤ)
    else
      (730952922279444480000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (93979661435928576000000000000:ℤ)
    else
      (11486403064391270400000000000000:ℤ))
    else
      (if j.val < 37 then
      (1357483998518968320000000000000000:ℤ)
    else
      (if j.val < 38 then
      (156632769059880960000000000000000000:ℤ)
    else
      (17751713826786508800000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1984015074758492160000000000000000000000:ℤ)
    else
      (104421846039920640000:ℤ))
    else
      (if j.val < 42 then
      (31326553811976192000000:ℤ)
    else
      (5221092301996032000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (730952922279444480000000000:ℤ)
    else
      (93979661435928576000000000000:ℤ))
    else
      (if j.val < 46 then
      (11486403064391270400000000000000:ℤ)
    else
      (if j.val < 47 then
      (104421846039920640000:ℤ)
    else
      (31326553811976192000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1067055601665613875904512000000:ℤ)
    else
      (320116680499684162771353600000000:ℤ))
    else
      (if j.val < 51 then
      (53352780083280693795225600000000000:ℤ)
    else
      (if j.val < 52 then
      (7469389211659297131331584000000000000:ℤ)
    else
      (960350041499052488314060800000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (117376116183217526349496320000000000000000:ℤ)
    else
      (13871722821652980386758656000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (1600583402498420813856768000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (1067055601665613875904512000000:ℤ)
    else
      (320116680499684162771353600000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (53352780083280693795225600000000000:ℤ)
    else
      (7469389211659297131331584000000000000:ℤ))
    else
      (if j.val < 61 then
      (10903921930384889846196537498009600000000:ℤ)
    else
      (if j.val < 62 then
      (3271176579115466953858961249402880000000000:ℤ)
    else
      (545196096519244492309826874900480000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (76327453512694228923375762486067200000000000000:ℤ)
    else
      (9813529737346400861576883748208640000000000000000:ℤ))
    else
      (if j.val < 66 then
      (1199431412342337883081619124781056000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (141750985095003568000554987474124800000000000000000000:ℤ)
    else
      (16355882895577334769294806247014400000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1853666728165431273853411374661632000000000000000000000000:ℤ)
    else
      (207174516677312907077734212462182400000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (10903921930384889846196537498009600000000:ℤ)
    else
      (if j.val < 72 then
      (3271176579115466953858961249402880000000000:ℤ)
    else
      (545196096519244492309826874900480000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (76327453512694228923375762486067200000000000000:ℤ)
    else
      (9813529737346400861576883748208640000000000000000:ℤ))
    else
      (if j.val < 76 then
      (1199431412342337883081619124781056000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (10903921930384889846196537498009600000000:ℤ)
    else
      (3271176579115466953858961249402880000000000:ℤ))))))))
def rowRow61 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (300:ℤ))
    else
      (if j.val < 3 then
      (50000:ℤ)
    else
      (7000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (900000000:ℤ)
    else
      (110000000000:ℤ))
    else
      (if j.val < 7 then
      (13000000000000:ℤ)
    else
      (if j.val < 8 then
      (1500000000000000:ℤ)
    else
      (170000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (19000000000000000000:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (2700:ℤ)
    else
      (if j.val < 13 then
      (450000:ℤ)
    else
      (63000000:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (8100000000:ℤ)
    else
      (990000000000:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (24300:ℤ)
    else
      (-10218700800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-3065610240000:ℤ)
    else
      (-510935040000000:ℤ))
    else
      (if j.val < 22 then
      (-71530905600000000:ℤ)
    else
      (if j.val < 23 then
      (-9196830720000000000:ℤ)
    else
      (-1124057088000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-132843110400000000000000:ℤ)
    else
      (-15328051200000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-91968307200:ℤ)
    else
      (if j.val < 28 then
      (-27590492160000:ℤ)
    else
      (-4598415360000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-643778150400000000:ℤ)
    else
      (11602427337768960000:ℤ))
    else
      (if j.val < 32 then
      (3480728201330688000000:ℤ)
    else
      (if j.val < 33 then
      (580121366888448000000000:ℤ)
    else
      (81216991364382720000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (10442184603992064000000000000:ℤ)
    else
      (1276267007154585600000000000000:ℤ))
    else
      (if j.val < 37 then
      (150831555390996480000000000000000:ℤ)
    else
      (if j.val < 38 then
      (17403641006653440000000000000000000:ℤ)
    else
      (1972412647420723200000000000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (220446119417610240000000000000000000000:ℤ)
    else
      (104421846039920640000:ℤ))
    else
      (if j.val < 42 then
      (31326553811976192000000:ℤ)
    else
      (5221092301996032000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (730952922279444480000000000:ℤ)
    else
      (93979661435928576000000000000:ℤ))
    else
      (if j.val < 46 then
      (11486403064391270400000000000000:ℤ)
    else
      (if j.val < 47 then
      (939796614359285760000:ℤ)
    else
      (281938984307785728000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-118561733518401541767168000000:ℤ)
    else
      (-35568520055520462530150400000000:ℤ))
    else
      (if j.val < 51 then
      (-5928086675920077088358400000000000:ℤ)
    else
      (if j.val < 52 then
      (-829932134628810792370176000000000000:ℤ)
    else
      (-106705560166561387590451200000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-13041790687024169594388480000000000000000:ℤ)
    else
      (-1541302535739220042973184000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-177842600277602312650752000000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-1067055601665613875904512000000:ℤ)
    else
      (-320116680499684162771353600000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-53352780083280693795225600000000000:ℤ)
    else
      (-7469389211659297131331584000000000000:ℤ))
    else
      (if j.val < 61 then
      (134616320128208516619710339481600000000:ℤ)
    else
      (if j.val < 62 then
      (40384896038462554985913101844480000000000:ℤ)
    else
      (6730816006410425830985516974080000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (942314240897459616337972376371200000000000000:ℤ)
    else
      (121154688115387664957739305533440000000000000000:ℤ))
    else
      (if j.val < 66 then
      (14807795214102936828168137342976000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (1750012161666710716056234413260800000000000000000000:ℤ)
    else
      (201924480192312774929565509222400000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (22884774421795447825350757711872000000000000000000000000:ℤ)
    else
      (2557710082435961815774496450150400000000000000000000000000:ℤ))
    else
      (if j.val < 71 then
      (1211546881153876649577393055334400000000:ℤ)
    else
      (if j.val < 72 then
      (363464064346162994873217916600320000000000:ℤ)
    else
      (60577344057693832478869652766720000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (8480828168077136547041751387340800000000000000:ℤ)
    else
      (1090392193038488984619653749800960000000000000000:ℤ))
    else
      (if j.val < 76 then
      (133270156926926431453513236086784000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (10903921930384889846196537498009600000000:ℤ)
    else
      (3271176579115466953858961249402880000000000:ℤ))))))))
def rowRow62 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (1728:ℤ))
    else
      (if j.val < 3 then
      (248832:ℤ)
    else
      (35831808:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 7 then
      (106993205379072:ℤ)
    else
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 12 then
      (1728:ℤ)
    else
      (if j.val < 13 then
      (248832:ℤ)
    else
      (35831808:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 17 then
      (12:ℤ)
    else
      (if j.val < 18 then
      (1728:ℤ)
    else
      (-1471492915200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-211894979788800:ℤ)
    else
      (-30512877089587200:ℤ))
    else
      (if j.val < 22 then
      (-4393854300900556800:ℤ)
    else
      (if j.val < 23 then
      (-632715019329680179200:ℤ)
    else
      (-91110962783473945804800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-13119978640820248195891200:ℤ)
    else
      (-1889276924278115740208332800:ℤ))
    else
      (if j.val < 27 then
      (-1471492915200:ℤ)
    else
      (if j.val < 28 then
      (-211894979788800:ℤ)
    else
      (-30512877089587200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-4393854300900556800:ℤ)
    else
      (180440949956982865920000:ℤ))
    else
      (if j.val < 32 then
      (25983496793805532692480000:ℤ)
    else
      (if j.val < 33 then
      (3741623538307996707717120000:ℤ)
    else
      (538793789516351525911265280000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (77586305690354619731222200320000:ℤ)
    else
      (11172428019411065241295996846080000:ℤ))
    else
      (if j.val < 37 then
      (1608829634795193394746623545835520000:ℤ)
    else
      (if j.val < 38 then
      (231671467410507848843513790600314880000:ℤ)
    else
      (33360691307113130233465985846445342720000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (4803939548224290753619101961888129351680000:ℤ)
    else
      (180440949956982865920000:ℤ))
    else
      (if j.val < 42 then
      (25983496793805532692480000:ℤ)
    else
      (3741623538307996707717120000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (538793789516351525911265280000:ℤ)
    else
      (77586305690354619731222200320000:ℤ))
    else
      (if j.val < 46 then
      (11172428019411065241295996846080000:ℤ)
    else
      (if j.val < 47 then
      (180440949956982865920000:ℤ)
    else
      (25983496793805532692480000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-22126464956138169330755960832000000:ℤ)
    else
      (-3186210953683896383628858359808000000:ℤ))
    else
      (if j.val < 51 then
      (-458814377330481079242555603812352000000:ℤ)
    else
      (if j.val < 52 then
      (-66069270335589275410928006948978688000000:ℤ)
    else
      (-9513974928324855659173633000652931072000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1370012389678779214921003152094022074368000000:ℤ)
    else
      (-197281784113744206948624453901539178708992000000:ℤ))
    else
      (if j.val < 56 then
      (-28408576912379165800601921361821641734094848000000:ℤ)
    else
      (if j.val < 57 then
      (-22126464956138169330755960832000000:ℤ)
    else
      (-3186210953683896383628858359808000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-458814377330481079242555603812352000000:ℤ)
    else
      (-66069270335589275410928006948978688000000:ℤ))
    else
      (if j.val < 61 then
      (2713244701781532910208776818704724787200000000:ℤ)
    else
      (if j.val < 62 then
      (390707237056540739070063861893480369356800000000:ℤ)
    else
      (56261842136141866426089196112661173187379200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (8101705267604428765356844240223208938982604800000000:ℤ)
    else
      (1166645558535037742211385570592142087213495091200000000:ℤ))
    else
      (if j.val < 66 then
      (167996960429045434878439522165268460558743293132800000000:ℤ)
    else
      (if j.val < 67 then
      (24191562301782542622495291191798658320459034211123200000000:ℤ)
    else
      (3483584971456686137639321931619006798146100926401740800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (501636235889762803820062358153136978933038533401850675200000000:ℤ)
    else
      (72235617968125843750088979574051724966357548809866497228800000000:ℤ))
    else
      (if j.val < 71 then
      (2713244701781532910208776818704724787200000000:ℤ)
    else
      (if j.val < 72 then
      (390707237056540739070063861893480369356800000000:ℤ)
    else
      (56261842136141866426089196112661173187379200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (8101705267604428765356844240223208938982604800000000:ℤ)
    else
      (1166645558535037742211385570592142087213495091200000000:ℤ))
    else
      (if j.val < 76 then
      (167996960429045434878439522165268460558743293132800000000:ℤ)
    else
      (if j.val < 77 then
      (2713244701781532910208776818704724787200000000:ℤ)
    else
      (390707237056540739070063861893480369356800000000:ℤ))))))))
def rowRow63 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (12:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1728:ℤ)
    else
      (248832:ℤ))
    else
      (if j.val < 22 then
      (35831808:ℤ)
    else
      (if j.val < 23 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (106993205379072:ℤ)
    else
      (15407021574586368:ℤ))
    else
      (if j.val < 27 then
      (12:ℤ)
    else
      (if j.val < 28 then
      (1728:ℤ)
    else
      (248832:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (35831808:ℤ)
    else
      (-2942985830400:ℤ))
    else
      (if j.val < 32 then
      (-423789959577600:ℤ)
    else
      (if j.val < 33 then
      (-61025754179174400:ℤ)
    else
      (-8787708601801113600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-1265430038659360358400:ℤ)
    else
      (-182221925566947891609600:ℤ))
    else
      (if j.val < 37 then
      (-26239957281640496391782400:ℤ)
    else
      (if j.val < 38 then
      (-3778553848556231480416665600:ℤ)
    else
      (-544111754192097333179999846400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-78352092603662015977919977881600:ℤ)
    else
      (-2942985830400:ℤ))
    else
      (if j.val < 42 then
      (-423789959577600:ℤ)
    else
      (-61025754179174400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-8787708601801113600:ℤ)
    else
      (-1265430038659360358400:ℤ))
    else
      (if j.val < 46 then
      (-182221925566947891609600:ℤ)
    else
      (if j.val < 47 then
      (-2942985830400:ℤ)
    else
      (-423789959577600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (541322849870948597760000:ℤ)
    else
      (77950490381416598077440000:ℤ))
    else
      (if j.val < 51 then
      (11224870614923990123151360000:ℤ)
    else
      (if j.val < 52 then
      (1616381368549054577733795840000:ℤ)
    else
      (232758917071063859193666600960000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (33517284058233195723887990538240000:ℤ)
    else
      (4826488904385580184239870637506560000:ℤ))
    else
      (if j.val < 56 then
      (695014402231523546530541371800944640000:ℤ)
    else
      (if j.val < 57 then
      (541322849870948597760000:ℤ)
    else
      (77950490381416598077440000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (11224870614923990123151360000:ℤ)
    else
      (1616381368549054577733795840000:ℤ))
    else
      (if j.val < 61 then
      (-88505859824552677323023843328000000:ℤ)
    else
      (if j.val < 62 then
      (-12744843814735585534515433439232000000:ℤ)
    else
      (-1835257509321924316970222415249408000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-264277081342357101643712027795914752000000:ℤ)
    else
      (-38055899713299422636694532002611724288000000:ℤ))
    else
      (if j.val < 66 then
      (-5480049558715116859684012608376088297472000000:ℤ)
    else
      (if j.val < 67 then
      (-789127136454976827794497815606156714835968000000:ℤ)
    else
      (-113634307649516663202407685447286566936379392000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-16363340301530399501146706704409265638838632448000000:ℤ)
    else
      (-2356321003420377528165125765434934251992763072512000000:ℤ))
    else
      (if j.val < 71 then
      (-88505859824552677323023843328000000:ℤ)
    else
      (if j.val < 72 then
      (-12744843814735585534515433439232000000:ℤ)
    else
      (-1835257509321924316970222415249408000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-264277081342357101643712027795914752000000:ℤ)
    else
      (-38055899713299422636694532002611724288000000:ℤ))
    else
      (if j.val < 76 then
      (-5480049558715116859684012608376088297472000000:ℤ)
    else
      (if j.val < 77 then
      (-88505859824552677323023843328000000:ℤ)
    else
      (-12744843814735585534515433439232000000:ℤ))))))))
def rowRow64 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (1728:ℤ))
    else
      (if j.val < 3 then
      (248832:ℤ)
    else
      (35831808:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 7 then
      (106993205379072:ℤ)
    else
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 12 then
      (1728:ℤ)
    else
      (if j.val < 13 then
      (248832:ℤ)
    else
      (35831808:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 17 then
      (12:ℤ)
    else
      (if j.val < 18 then
      (1728:ℤ)
    else
      (-2942985830400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-423789959577600:ℤ)
    else
      (-61025754179174400:ℤ))
    else
      (if j.val < 22 then
      (-8787708601801113600:ℤ)
    else
      (if j.val < 23 then
      (-1265430038659360358400:ℤ)
    else
      (-182221925566947891609600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-26239957281640496391782400:ℤ)
    else
      (-3778553848556231480416665600:ℤ))
    else
      (if j.val < 27 then
      (-2942985830400:ℤ)
    else
      (if j.val < 28 then
      (-423789959577600:ℤ)
    else
      (-61025754179174400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-8787708601801113600:ℤ)
    else
      (721763799827931463680000:ℤ))
    else
      (if j.val < 32 then
      (103933987175222130769920000:ℤ)
    else
      (if j.val < 33 then
      (14966494153231986830868480000:ℤ)
    else
      (2155175158065406103645061120000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (310345222761418478924888801280000:ℤ)
    else
      (44689712077644260965183987384320000:ℤ))
    else
      (if j.val < 37 then
      (6435318539180773578986494183342080000:ℤ)
    else
      (if j.val < 38 then
      (926685869642031395374055162401259520000:ℤ)
    else
      (133442765228452520933863943385781370880000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (19215758192897163014476407847552517406720000:ℤ)
    else
      (721763799827931463680000:ℤ))
    else
      (if j.val < 42 then
      (103933987175222130769920000:ℤ)
    else
      (14966494153231986830868480000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2155175158065406103645061120000:ℤ)
    else
      (310345222761418478924888801280000:ℤ))
    else
      (if j.val < 46 then
      (44689712077644260965183987384320000:ℤ)
    else
      (if j.val < 47 then
      (721763799827931463680000:ℤ)
    else
      (103933987175222130769920000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-177011719649105354646047686656000000:ℤ)
    else
      (-25489687629471171069030866878464000000:ℤ))
    else
      (if j.val < 51 then
      (-3670515018643848633940444830498816000000:ℤ)
    else
      (if j.val < 52 then
      (-528554162684714203287424055591829504000000:ℤ)
    else
      (-76111799426598845273389064005223448576000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-10960099117430233719368025216752176594944000000:ℤ)
    else
      (-1578254272909953655588995631212313429671936000000:ℤ))
    else
      (if j.val < 56 then
      (-227268615299033326404815370894573133872758784000000:ℤ)
    else
      (if j.val < 57 then
      (-177011719649105354646047686656000000:ℤ)
    else
      (-25489687629471171069030866878464000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-3670515018643848633940444830498816000000:ℤ)
    else
      (-528554162684714203287424055591829504000000:ℤ))
    else
      (if j.val < 61 then
      (43411915228504526563340429099275596595200000000:ℤ)
    else
      (if j.val < 62 then
      (6251315792904651825121021790295685909708800000000:ℤ)
    else
      (900189474178269862817427137802578770998067200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (129627284281670860245709507843571343023721676800000000:ℤ)
    else
      (18666328936560603875382169129474273395415921459200000000:ℤ))
    else
      (if j.val < 66 then
      (2687951366864726958055032354644295368939892690124800000000:ℤ)
    else
      (if j.val < 67 then
      (387064996828520681959924659068778533127344547377971200000000:ℤ)
    else
      (55737359543306978202229150905904108770337614822427852800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (8026179774236204861120997730450191662928616534429610803200000000:ℤ)
    else
      (1155769887490013500001423673184827599461720780957863955660800000000:ℤ))
    else
      (if j.val < 71 then
      (43411915228504526563340429099275596595200000000:ℤ)
    else
      (if j.val < 72 then
      (6251315792904651825121021790295685909708800000000:ℤ)
    else
      (900189474178269862817427137802578770998067200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (129627284281670860245709507843571343023721676800000000:ℤ)
    else
      (18666328936560603875382169129474273395415921459200000000:ℤ))
    else
      (if j.val < 76 then
      (2687951366864726958055032354644295368939892690124800000000:ℤ)
    else
      (if j.val < 77 then
      (43411915228504526563340429099275596595200000000:ℤ)
    else
      (6251315792904651825121021790295685909708800000000:ℤ))))))))
def rowRow65 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (1728:ℤ))
    else
      (if j.val < 3 then
      (248832:ℤ)
    else
      (35831808:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 7 then
      (106993205379072:ℤ)
    else
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 12 then
      (1728:ℤ)
    else
      (if j.val < 13 then
      (248832:ℤ)
    else
      (35831808:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 17 then
      (12:ℤ)
    else
      (if j.val < 18 then
      (1728:ℤ)
    else
      (-735746457600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-105947489894400:ℤ)
    else
      (-15256438544793600:ℤ))
    else
      (if j.val < 22 then
      (-2196927150450278400:ℤ)
    else
      (if j.val < 23 then
      (-316357509664840089600:ℤ)
    else
      (-45555481391736972902400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-6559989320410124097945600:ℤ)
    else
      (-944638462139057870104166400:ℤ))
    else
      (if j.val < 27 then
      (-735746457600:ℤ)
    else
      (if j.val < 28 then
      (-105947489894400:ℤ)
    else
      (-15256438544793600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-2196927150450278400:ℤ)
    else
      (45110237489245716480000:ℤ))
    else
      (if j.val < 32 then
      (6495874198451383173120000:ℤ)
    else
      (if j.val < 33 then
      (935405884576999176929280000:ℤ)
    else
      (134698447379087881477816320000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (19396576422588654932805550080000:ℤ)
    else
      (2793107004852766310323999211520000:ℤ))
    else
      (if j.val < 37 then
      (402207408698798348686655886458880000:ℤ)
    else
      (if j.val < 38 then
      (57917866852626962210878447650078720000:ℤ)
    else
      (8340172826778282558366496461611335680000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1200984887056072688404775490472032337920000:ℤ)
    else
      (45110237489245716480000:ℤ))
    else
      (if j.val < 42 then
      (6495874198451383173120000:ℤ)
    else
      (935405884576999176929280000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (134698447379087881477816320000:ℤ)
    else
      (19396576422588654932805550080000:ℤ))
    else
      (if j.val < 46 then
      (2793107004852766310323999211520000:ℤ)
    else
      (if j.val < 47 then
      (45110237489245716480000:ℤ)
    else
      (6495874198451383173120000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-2765808119517271166344495104000000:ℤ)
    else
      (-398276369210487047953607294976000000:ℤ))
    else
      (if j.val < 51 then
      (-57351797166310134905319450476544000000:ℤ)
    else
      (if j.val < 52 then
      (-8258658791948659426366000868622336000000:ℤ)
    else
      (-1189246866040606957396704125081616384000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-171251548709847401865125394011752759296000000:ℤ)
    else
      (-24660223014218025868578056737692397338624000000:ℤ))
    else
      (if j.val < 56 then
      (-3551072114047395725075240170227705216761856000000:ℤ)
    else
      (if j.val < 57 then
      (-2765808119517271166344495104000000:ℤ)
    else
      (-398276369210487047953607294976000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-57351797166310134905319450476544000000:ℤ)
    else
      (-8258658791948659426366000868622336000000:ℤ))
    else
      (if j.val < 61 then
      (169577793861345806888048551169045299200000000:ℤ)
    else
      (if j.val < 62 then
      (24419202316033796191878991368342523084800000000:ℤ)
    else
      (3516365133508866651630574757041323324211200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (506356579225276797834802765013950558686412800000000:ℤ)
    else
      (72915347408439858888211598162008880450843443200000000:ℤ))
    else
      (if j.val < 66 then
      (10499810026815339679902470135329278784921455820800000000:ℤ)
    else
      (if j.val < 67 then
      (1511972643861408913905955699487416145028689638195200000000:ℤ)
    else
      (217724060716042883602457620726187924884131307900108800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (31352264743110175238753897384571061183314908337615667200000000:ℤ)
    else
      (4514726123007865234380561223378232810397346800616656076800000000:ℤ))
    else
      (if j.val < 71 then
      (169577793861345806888048551169045299200000000:ℤ)
    else
      (if j.val < 72 then
      (24419202316033796191878991368342523084800000000:ℤ)
    else
      (3516365133508866651630574757041323324211200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (506356579225276797834802765013950558686412800000000:ℤ)
    else
      (72915347408439858888211598162008880450843443200000000:ℤ))
    else
      (if j.val < 76 then
      (10499810026815339679902470135329278784921455820800000000:ℤ)
    else
      (if j.val < 77 then
      (169577793861345806888048551169045299200000000:ℤ)
    else
      (24419202316033796191878991368342523084800000000:ℤ))))))))
def rowRow66 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (24:ℤ))
    else
      (if j.val < 12 then
      (3456:ℤ)
    else
      (if j.val < 13 then
      (497664:ℤ)
    else
      (71663616:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (10319560704:ℤ)
    else
      (1486016741376:ℤ))
    else
      (if j.val < 17 then
      (48:ℤ)
    else
      (if j.val < 18 then
      (6912:ℤ)
    else
      (-1471492915200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-211894979788800:ℤ)
    else
      (-30512877089587200:ℤ))
    else
      (if j.val < 22 then
      (-4393854300900556800:ℤ)
    else
      (if j.val < 23 then
      (-632715019329680179200:ℤ)
    else
      (-91110962783473945804800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-13119978640820248195891200:ℤ)
    else
      (-1889276924278115740208332800:ℤ))
    else
      (if j.val < 27 then
      (-4414478745600:ℤ)
    else
      (if j.val < 28 then
      (-635684939366400:ℤ)
    else
      (-91538631268761600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-13181562902701670400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (360881899913965731840000:ℤ))
    else
      (if j.val < 42 then
      (51966993587611065384960000:ℤ)
    else
      (7483247076615993415434240000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1077587579032703051822530560000:ℤ)
    else
      (155172611380709239462444400640000:ℤ))
    else
      (if j.val < 46 then
      (22344856038822130482591993692160000:ℤ)
    else
      (if j.val < 47 then
      (721763799827931463680000:ℤ)
    else
      (103933987175222130769920000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-22126464956138169330755960832000000:ℤ)
    else
      (-3186210953683896383628858359808000000:ℤ))
    else
      (if j.val < 51 then
      (-458814377330481079242555603812352000000:ℤ)
    else
      (if j.val < 52 then
      (-66069270335589275410928006948978688000000:ℤ)
    else
      (-9513974928324855659173633000652931072000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1370012389678779214921003152094022074368000000:ℤ)
    else
      (-197281784113744206948624453901539178708992000000:ℤ))
    else
      (if j.val < 56 then
      (-28408576912379165800601921361821641734094848000000:ℤ)
    else
      (if j.val < 57 then
      (-66379394868414507992267882496000000:ℤ)
    else
      (-9558632861051689150886575079424000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-1376443131991443237727666811437056000000:ℤ)
    else
      (-198207811006767826232784020846936064000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (5426489403563065820417553637409449574400000000:ℤ)
    else
      (if j.val < 72 then
      (781414474113081478140127723786960738713600000000:ℤ)
    else
      (112523684272283732852178392225322346374758400000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (16203410535208857530713688480446417877965209600000000:ℤ)
    else
      (2333291117070075484422771141184284174426990182400000000:ℤ))
    else
      (if j.val < 76 then
      (335993920858090869756879044330536921117486586265600000000:ℤ)
    else
      (if j.val < 77 then
      (10852978807126131640835107274818899148800000000:ℤ)
    else
      (1562828948226162956280255447573921477427200000000:ℤ))))))))
def rowRow67 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (1728:ℤ))
    else
      (if j.val < 3 then
      (248832:ℤ)
    else
      (35831808:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 7 then
      (106993205379072:ℤ)
    else
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (108:ℤ))
    else
      (if j.val < 12 then
      (15552:ℤ)
    else
      (if j.val < 13 then
      (2239488:ℤ)
    else
      (322486272:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (46438023168:ℤ)
    else
      (6687075336192:ℤ))
    else
      (if j.val < 17 then
      (972:ℤ)
    else
      (if j.val < 18 then
      (139968:ℤ)
    else
      (1471492915200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (211894979788800:ℤ)
    else
      (30512877089587200:ℤ))
    else
      (if j.val < 22 then
      (4393854300900556800:ℤ)
    else
      (if j.val < 23 then
      (632715019329680179200:ℤ)
    else
      (91110962783473945804800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (13119978640820248195891200:ℤ)
    else
      (1889276924278115740208332800:ℤ))
    else
      (if j.val < 27 then
      (13243436236800:ℤ)
    else
      (if j.val < 28 then
      (1907054818099200:ℤ)
    else
      (274615893806284800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (39544688708105011200:ℤ)
    else
      (20048994439664762880000:ℤ))
    else
      (if j.val < 32 then
      (2887055199311725854720000:ℤ)
    else
      (if j.val < 33 then
      (415735948700888523079680000:ℤ)
    else
      (59865976612927947323473920000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (8620700632261624414580244480000:ℤ)
    else
      (1241380891045673915699555205120000:ℤ))
    else
      (if j.val < 37 then
      (178758848310577043860735949537280000:ℤ)
    else
      (if j.val < 38 then
      (25741274156723094315945976733368320000:ℤ)
    else
      (3706743478568125581496220649605038080000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (533771060913810083735455773543125483520000:ℤ)
    else
      (180440949956982865920000:ℤ))
    else
      (if j.val < 42 then
      (25983496793805532692480000:ℤ)
    else
      (3741623538307996707717120000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (538793789516351525911265280000:ℤ)
    else
      (77586305690354619731222200320000:ℤ))
    else
      (if j.val < 46 then
      (11172428019411065241295996846080000:ℤ)
    else
      (if j.val < 47 then
      (1623968549612845793280000:ℤ)
    else
      (233851471144249794232320000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (2458496106237574370083995648000000:ℤ)
    else
      (354023439298210709292095373312000000:ℤ))
    else
      (if j.val < 51 then
      (50979375258942342138061733756928000000:ℤ)
    else
      (if j.val < 52 then
      (7341030037287697267880889660997632000000:ℤ)
    else
      (1057108325369428406574848111183659008000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (152223598853197690546778128010446897152000000:ℤ)
    else
      (21920198234860467438736050433504353189888000000:ℤ))
    else
      (if j.val < 56 then
      (3156508545819907311177991262424626859343872000000:ℤ)
    else
      (if j.val < 57 then
      (22126464956138169330755960832000000:ℤ)
    else
      (3186210953683896383628858359808000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (458814377330481079242555603812352000000:ℤ)
    else
      (66069270335589275410928006948978688000000:ℤ))
    else
      (if j.val < 61 then
      (33496848170142381607515763193885491200000000:ℤ)
    else
      (if j.val < 62 then
      (4823546136500502951482269899919510732800000000:ℤ)
    else
      (694590643656072425013446865588409545523200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (100021052686474429201936348644730974555340800000000:ℤ)
    else
      (14403031586852317805078834204841260335969075200000000:ℤ))
    else
      (if j.val < 66 then
      (2074036548506733763931352125497141488379546828800000000:ℤ)
    else
      (if j.val < 67 then
      (298661262984969662006114706071588374326654743347200000000:ℤ)
    else
      (43007221869835631328880517674308725903038283041996800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (6193039949256330911358794545100456530037512758047539200000000:ℤ)
    else
      (891797752692911651235666414494465740325401837158845644800000000:ℤ))
    else
      (if j.val < 71 then
      (301471633531281434467641868744969420800000000:ℤ)
    else
      (if j.val < 72 then
      (43411915228504526563340429099275596595200000000:ℤ)
    else
      (6251315792904651825121021790295685909708800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (900189474178269862817427137802578770998067200000000:ℤ)
    else
      (129627284281670860245709507843571343023721676800000000:ℤ))
    else
      (if j.val < 76 then
      (18666328936560603875382169129474273395415921459200000000:ℤ)
    else
      (if j.val < 77 then
      (2713244701781532910208776818704724787200000000:ℤ)
    else
      (390707237056540739070063861893480369356800000000:ℤ))))))))
def rowRow68 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (36:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (5184:ℤ)
    else
      (746496:ℤ))
    else
      (if j.val < 22 then
      (107495424:ℤ)
    else
      (if j.val < 23 then
      (15479341056:ℤ)
    else
      (2229025112064:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (320979616137216:ℤ)
    else
      (46221064723759104:ℤ))
    else
      (if j.val < 27 then
      (324:ℤ)
    else
      (if j.val < 28 then
      (46656:ℤ)
    else
      (6718464:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (967458816:ℤ)
    else
      (980995276800:ℤ))
    else
      (if j.val < 32 then
      (141263319859200:ℤ)
    else
      (if j.val < 33 then
      (20341918059724800:ℤ)
    else
      (2929236200600371200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (421810012886453452800:ℤ)
    else
      (60740641855649297203200:ℤ))
    else
      (if j.val < 37 then
      (8746652427213498797260800:ℤ)
    else
      (if j.val < 38 then
      (1259517949518743826805555200:ℤ)
    else
      (181370584730699111059999948800:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (26117364201220671992639992627200:ℤ)
    else
      (8828957491200:ℤ))
    else
      (if j.val < 42 then
      (1271369878732800:ℤ)
    else
      (183077262537523200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (26363125805403340800:ℤ)
    else
      (3796290115978081075200:ℤ))
    else
      (if j.val < 46 then
      (546665776700843674828800:ℤ)
    else
      (if j.val < 47 then
      (79460617420800:ℤ)
    else
      (11442328908595200:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (180440949956982865920000:ℤ)
    else
      (25983496793805532692480000:ℤ))
    else
      (if j.val < 51 then
      (3741623538307996707717120000:ℤ)
    else
      (if j.val < 52 then
      (538793789516351525911265280000:ℤ)
    else
      (77586305690354619731222200320000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (11172428019411065241295996846080000:ℤ)
    else
      (1608829634795193394746623545835520000:ℤ))
    else
      (if j.val < 56 then
      (231671467410507848843513790600314880000:ℤ)
    else
      (if j.val < 57 then
      (1623968549612845793280000:ℤ)
    else
      (233851471144249794232320000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (33674611844771970369454080000:ℤ)
    else
      (4849144105647163733201387520000:ℤ))
    else
      (if j.val < 61 then
      (3277994808316765826778660864000000:ℤ)
    else
      (if j.val < 62 then
      (472031252397614279056127164416000000:ℤ)
    else
      (67972500345256456184082311675904000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (9788040049716929690507852881330176000000:ℤ)
    else
      (1409477767159237875433130814911545344000000:ℤ))
    else
      (if j.val < 66 then
      (202964798470930254062370837347262529536000000:ℤ)
    else
      (if j.val < 67 then
      (29226930979813956584981400578005804253184000000:ℤ)
    else
      (4208678061093209748237321683232835812458496000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (606049640797422203746174322385528356994023424000000:ℤ)
    else
      (87271148274828797339449102423516083407139373056000000:ℤ))
    else
      (if j.val < 71 then
      (29501953274850892441007947776000000:ℤ)
    else
      (if j.val < 72 then
      (4248281271578528511505144479744000000:ℤ)
    else
      (611752503107308105656740805083136000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (88092360447452367214570675931971584000000:ℤ)
    else
      (12685299904433140878898177334203908096000000:ℤ))
    else
      (if j.val < 76 then
      (1826683186238372286561337536125362765824000000:ℤ)
    else
      (if j.val < 77 then
      (265517579473658031969071529984000000:ℤ)
    else
      (38234531444206756603546300317696000000:ℤ))))))))
def rowRow69 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (1728:ℤ))
    else
      (if j.val < 3 then
      (248832:ℤ)
    else
      (35831808:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 7 then
      (106993205379072:ℤ)
    else
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (108:ℤ))
    else
      (if j.val < 12 then
      (15552:ℤ)
    else
      (if j.val < 13 then
      (2239488:ℤ)
    else
      (322486272:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (46438023168:ℤ)
    else
      (6687075336192:ℤ))
    else
      (if j.val < 17 then
      (972:ℤ)
    else
      (if j.val < 18 then
      (139968:ℤ)
    else
      (2942985830400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (423789959577600:ℤ)
    else
      (61025754179174400:ℤ))
    else
      (if j.val < 22 then
      (8787708601801113600:ℤ)
    else
      (if j.val < 23 then
      (1265430038659360358400:ℤ)
    else
      (182221925566947891609600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (26239957281640496391782400:ℤ)
    else
      (3778553848556231480416665600:ℤ))
    else
      (if j.val < 27 then
      (26486872473600:ℤ)
    else
      (if j.val < 28 then
      (3814109636198400:ℤ)
    else
      (549231787612569600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (79089377416210022400:ℤ)
    else
      (80195977758659051520000:ℤ))
    else
      (if j.val < 32 then
      (11548220797246903418880000:ℤ)
    else
      (if j.val < 33 then
      (1662943794803554092318720000:ℤ)
    else
      (239463906451711789293895680000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (34482802529046497658320977920000:ℤ)
    else
      (4965523564182695662798220820480000:ℤ))
    else
      (if j.val < 37 then
      (715035393242308175442943798149120000:ℤ)
    else
      (if j.val < 38 then
      (102965096626892377263783906933473280000:ℤ)
    else
      (14826973914272502325984882598420152320000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (2135084243655240334941823094172501934080000:ℤ)
    else
      (721763799827931463680000:ℤ))
    else
      (if j.val < 42 then
      (103933987175222130769920000:ℤ)
    else
      (14966494153231986830868480000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2155175158065406103645061120000:ℤ)
    else
      (310345222761418478924888801280000:ℤ))
    else
      (if j.val < 46 then
      (44689712077644260965183987384320000:ℤ)
    else
      (if j.val < 47 then
      (6495874198451383173120000:ℤ)
    else
      (935405884576999176929280000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (19667968849900594960671965184000000:ℤ)
    else
      (2832187514385685674336762986496000000:ℤ))
    else
      (if j.val < 51 then
      (407835002071538737104493870055424000000:ℤ)
    else
      (if j.val < 52 then
      (58728240298301578143047117287981056000000:ℤ)
    else
      (8456866602955427252598784889469272064000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1217788790825581524374225024083575177216000000:ℤ)
    else
      (175361585878883739509888403468034825519104000000:ℤ))
    else
      (if j.val < 56 then
      (25252068366559258489423930099397014874750976000000:ℤ)
    else
      (if j.val < 57 then
      (177011719649105354646047686656000000:ℤ)
    else
      (25489687629471171069030866878464000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (3670515018643848633940444830498816000000:ℤ)
    else
      (528554162684714203287424055591829504000000:ℤ))
    else
      (if j.val < 61 then
      (535949570722278105720252211102167859200000000:ℤ)
    else
      (if j.val < 62 then
      (77176738184008047223716318398712171724800000000:ℤ)
    else
      (11113450298497158800215149849414552728371200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1600336842983590867230981578315695592885452800000000:ℤ)
    else
      (230448505389637084881261347277460165375505203200000000:ℤ))
    else
      (if j.val < 66 then
      (33184584776107740222901634007954263814072749260800000000:ℤ)
    else
      (if j.val < 67 then
      (4778580207759514592097835297145413989226475893555200000000:ℤ)
    else
      (688115549917370101262088282788939614448612528671948800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (99088639188101294581740712721607304480600204128760627200000000:ℤ)
    else
      (14268764043086586419770662631911451845206429394541530316800000000:ℤ))
    else
      (if j.val < 71 then
      (4823546136500502951482269899919510732800000000:ℤ)
    else
      (if j.val < 72 then
      (694590643656072425013446865588409545523200000000:ℤ)
    else
      (100021052686474429201936348644730974555340800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (14403031586852317805078834204841260335969075200000000:ℤ)
    else
      (2074036548506733763931352125497141488379546828800000000:ℤ))
    else
      (if j.val < 76 then
      (298661262984969662006114706071588374326654743347200000000:ℤ)
    else
      (if j.val < 77 then
      (43411915228504526563340429099275596595200000000:ℤ)
    else
      (6251315792904651825121021790295685909708800000000:ℤ))))))))
def rowRow70 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (1728:ℤ))
    else
      (if j.val < 3 then
      (248832:ℤ)
    else
      (35831808:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5159780352:ℤ)
    else
      (743008370688:ℤ))
    else
      (if j.val < 7 then
      (106993205379072:ℤ)
    else
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (108:ℤ))
    else
      (if j.val < 12 then
      (15552:ℤ)
    else
      (if j.val < 13 then
      (2239488:ℤ)
    else
      (322486272:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (46438023168:ℤ)
    else
      (6687075336192:ℤ))
    else
      (if j.val < 17 then
      (972:ℤ)
    else
      (if j.val < 18 then
      (139968:ℤ)
    else
      (735746457600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (105947489894400:ℤ)
    else
      (15256438544793600:ℤ))
    else
      (if j.val < 22 then
      (2196927150450278400:ℤ)
    else
      (if j.val < 23 then
      (316357509664840089600:ℤ)
    else
      (45555481391736972902400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (6559989320410124097945600:ℤ)
    else
      (944638462139057870104166400:ℤ))
    else
      (if j.val < 27 then
      (6621718118400:ℤ)
    else
      (if j.val < 28 then
      (953527409049600:ℤ)
    else
      (137307946903142400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (19772344354052505600:ℤ)
    else
      (5012248609916190720000:ℤ))
    else
      (if j.val < 32 then
      (721763799827931463680000:ℤ)
    else
      (if j.val < 33 then
      (103933987175222130769920000:ℤ)
    else
      (14966494153231986830868480000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (2155175158065406103645061120000:ℤ)
    else
      (310345222761418478924888801280000:ℤ))
    else
      (if j.val < 37 then
      (44689712077644260965183987384320000:ℤ)
    else
      (if j.val < 38 then
      (6435318539180773578986494183342080000:ℤ)
    else
      (926685869642031395374055162401259520000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (133442765228452520933863943385781370880000:ℤ)
    else
      (45110237489245716480000:ℤ))
    else
      (if j.val < 42 then
      (6495874198451383173120000:ℤ)
    else
      (935405884576999176929280000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (134698447379087881477816320000:ℤ)
    else
      (19396576422588654932805550080000:ℤ))
    else
      (if j.val < 46 then
      (2793107004852766310323999211520000:ℤ)
    else
      (if j.val < 47 then
      (405992137403211448320000:ℤ)
    else
      (58462867786062448558080000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (307312013279696796260499456000000:ℤ)
    else
      (44252929912276338661511921664000000:ℤ))
    else
      (if j.val < 51 then
      (6372421907367792767257716719616000000:ℤ)
    else
      (if j.val < 52 then
      (917628754660962158485111207624704000000:ℤ)
    else
      (132138540671178550821856013897957376000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (19027949856649711318347266001305862144000000:ℤ)
    else
      (2740024779357558429842006304188044148736000000:ℤ))
    else
      (if j.val < 56 then
      (394563568227488413897248907803078357417984000000:ℤ)
    else
      (if j.val < 57 then
      (2765808119517271166344495104000000:ℤ)
    else
      (398276369210487047953607294976000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (57351797166310134905319450476544000000:ℤ)
    else
      (8258658791948659426366000868622336000000:ℤ))
    else
      (if j.val < 61 then
      (2093553010633898850469735199617843200000000:ℤ)
    else
      (if j.val < 62 then
      (301471633531281434467641868744969420800000000:ℤ)
    else
      (43411915228504526563340429099275596595200000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (6251315792904651825121021790295685909708800000000:ℤ)
    else
      (900189474178269862817427137802578770998067200000000:ℤ))
    else
      (if j.val < 66 then
      (129627284281670860245709507843571343023721676800000000:ℤ)
    else
      (if j.val < 67 then
      (18666328936560603875382169129474273395415921459200000000:ℤ)
    else
      (2687951366864726958055032354644295368939892690124800000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (387064996828520681959924659068778533127344547377971200000000:ℤ)
    else
      (55737359543306978202229150905904108770337614822427852800000000:ℤ))
    else
      (if j.val < 71 then
      (18841977095705089654227616796560588800000000:ℤ)
    else
      (if j.val < 72 then
      (2713244701781532910208776818704724787200000000:ℤ)
    else
      (390707237056540739070063861893480369356800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (56261842136141866426089196112661173187379200000000:ℤ)
    else
      (8101705267604428765356844240223208938982604800000000:ℤ))
    else
      (if j.val < 76 then
      (1166645558535037742211385570592142087213495091200000000:ℤ)
    else
      (if j.val < 77 then
      (169577793861345806888048551169045299200000000:ℤ)
    else
      (24419202316033796191878991368342523084800000000:ℤ))))))))
def rowRow71 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (72:ℤ))
    else
      (if j.val < 12 then
      (10368:ℤ)
    else
      (if j.val < 13 then
      (1492992:ℤ)
    else
      (214990848:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (30958682112:ℤ)
    else
      (4458050224128:ℤ))
    else
      (if j.val < 17 then
      (1296:ℤ)
    else
      (if j.val < 18 then
      (186624:ℤ)
    else
      (490497638400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (70631659929600:ℤ)
    else
      (10170959029862400:ℤ))
    else
      (if j.val < 22 then
      (1464618100300185600:ℤ)
    else
      (if j.val < 23 then
      (210905006443226726400:ℤ)
    else
      (30370320927824648601600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (4373326213606749398630400:ℤ)
    else
      (629758974759371913402777600:ℤ))
    else
      (if j.val < 27 then
      (13243436236800:ℤ)
    else
      (if j.val < 28 then
      (1907054818099200:ℤ)
    else
      (274615893806284800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (39544688708105011200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (120293966637988577280000:ℤ))
    else
      (if j.val < 42 then
      (17322331195870355128320000:ℤ)
    else
      (2494415692205331138478080000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (359195859677567683940843520000:ℤ)
    else
      (51724203793569746487481466880000:ℤ))
    else
      (if j.val < 46 then
      (7448285346274043494197331230720000:ℤ)
    else
      (if j.val < 47 then
      (2165291399483794391040000:ℤ)
    else
      (311801961525666392309760000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (819498702079191456694665216000000:ℤ)
    else
      (118007813099403569764031791104000000:ℤ))
    else
      (if j.val < 51 then
      (16993125086314114046020577918976000000:ℤ)
    else
      (if j.val < 52 then
      (2447010012429232422626963220332544000000:ℤ)
    else
      (352369441789809468858282703727886336000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (50741199617732563515592709336815632384000000:ℤ)
    else
      (7306732744953489146245350144501451063296000000:ℤ))
    else
      (if j.val < 56 then
      (1052169515273302437059330420808208953114624000000:ℤ)
    else
      (if j.val < 57 then
      (22126464956138169330755960832000000:ℤ)
    else
      (3186210953683896383628858359808000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (458814377330481079242555603812352000000:ℤ)
    else
      (66069270335589275410928006948978688000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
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
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (200981089020854289645094579163312947200000000:ℤ)
    else
      (if j.val < 72 then
      (28941276819003017708893619399517064396800000000:ℤ)
    else
      (4167543861936434550080681193530457273139200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (600126316118846575211618091868385847332044800000000:ℤ)
    else
      (86418189521113906830473005229047562015814451200000000:ℤ))
    else
      (if j.val < 76 then
      (12444219291040402583588112752982848930277280972800000000:ℤ)
    else
      (if j.val < 77 then
      (3617659602375377213611702424939633049600000000:ℤ)
    else
      (520942982742054318760085149191307159142400000000:ℤ))))))))
def rowRow72 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (432:ℤ))
    else
      (if j.val < 3 then
      (103680:ℤ)
    else
      (20901888:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (3869835264:ℤ)
    else
      (681091006464:ℤ))
    else
      (if j.val < 7 then
      (115909305827328:ℤ)
    else
      (if j.val < 8 then
      (19258776968232960:ℤ)
    else
      (3143032401215619072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (505843332336819634176:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (432:ℤ)
    else
      (if j.val < 13 then
      (103680:ℤ)
    else
      (20901888:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (3869835264:ℤ)
    else
      (681091006464:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (432:ℤ)
    else
      (-122624409600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-52973744947200:ℤ)
    else
      (-12713698787328000:ℤ))
    else
      (if j.val < 22 then
      (-2563081675525324800:ℤ)
    else
      (if j.val < 23 then
      (-474536264497260134400:ℤ)
    else
      (-83518382551517783654400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-14213310194221935545548800:ℤ)
    else
      (-2361596155347644675260416000:ℤ))
    else
      (if j.val < 27 then
      (-122624409600:ℤ)
    else
      (if j.val < 28 then
      (-52973744947200:ℤ)
    else
      (-12713698787328000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-2563081675525324800:ℤ)
    else
      (15036745829748572160000:ℤ))
    else
      (if j.val < 32 then
      (6495874198451383173120000:ℤ)
    else
      (if j.val < 33 then
      (1559009807628331961548800000:ℤ)
    else
      (314296377217871723448238080000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (58189729267765964798416650240000:ℤ)
    else
      (10241392351126809804521330442240000:ℤ))
    else
      (if j.val < 37 then
      (1742898771028126177642175507988480000:ℤ)
    else
      (if j.val < 38 then
      (289589334263134811054392238250393600000:ℤ)
    else
      (47260979351743601164076813282464235520000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (7606237618021793693230244772989538140160000:ℤ)
    else
      (15036745829748572160000:ℤ))
    else
      (if j.val < 42 then
      (6495874198451383173120000:ℤ)
    else
      (1559009807628331961548800000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (314296377217871723448238080000:ℤ)
    else
      (58189729267765964798416650240000:ℤ))
    else
      (if j.val < 46 then
      (10241392351126809804521330442240000:ℤ)
    else
      (if j.val < 47 then
      (15036745829748572160000:ℤ)
    else
      (6495874198451383173120000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-1843872079678180777562996736000000:ℤ)
    else
      (-796552738420974095907214589952000000:ℤ))
    else
      (if j.val < 51 then
      (-191172657221033783017731501588480000000:ℤ)
    else
      (if j.val < 52 then
      (-38540407695760410656374670720237568000000:ℤ)
    else
      (-7135481196243641744380224750489698304000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1255844690538880947010919556086186901504000000:ℤ)
    else
      (-213721932789889557527676491726667443601408000000:ℤ))
    else
      (if j.val < 56 then
      (-35510721140473957250752401702277052167618560000000:ℤ)
    else
      (if j.val < 57 then
      (-1843872079678180777562996736000000:ℤ)
    else
      (-796552738420974095907214589952000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-191172657221033783017731501588480000000:ℤ)
    else
      (-38540407695760410656374670720237568000000:ℤ))
    else
      (if j.val < 61 then
      (226103725148461075850731401558727065600000000:ℤ)
    else
      (if j.val < 62 then
      (97676809264135184767515965473370092339200000000:ℤ)
    else
      (23442434223392444344203831713608822161408000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (4725994739435916779791492473463538547739852800000000:ℤ)
    else
      (874984168901278306658539177944106565410121318400000000:ℤ))
    else
      (if j.val < 66 then
      (153997213726624981971902895318162755512181352038400000000:ℤ)
    else
      (if j.val < 67 then
      (26207525826931087841036565457781879847163953728716800000000:ℤ)
    else
      (4354481214320857672049152414523758497682626158002176000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (710651334177163972078421674050277386821804588985955123200000000:ℤ)
    else
      (114373061782865919270974217658915231196732785615621953945600000000:ℤ))
    else
      (if j.val < 71 then
      (226103725148461075850731401558727065600000000:ℤ)
    else
      (if j.val < 72 then
      (97676809264135184767515965473370092339200000000:ℤ)
    else
      (23442434223392444344203831713608822161408000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (4725994739435916779791492473463538547739852800000000:ℤ)
    else
      (874984168901278306658539177944106565410121318400000000:ℤ))
    else
      (if j.val < 76 then
      (153997213726624981971902895318162755512181352038400000000:ℤ)
    else
      (if j.val < 77 then
      (226103725148461075850731401558727065600000000:ℤ)
    else
      (97676809264135184767515965473370092339200000000:ℤ))))))))
def rowRow73 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (432:ℤ))
    else
      (if j.val < 3 then
      (103680:ℤ)
    else
      (20901888:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (3869835264:ℤ)
    else
      (681091006464:ℤ))
    else
      (if j.val < 7 then
      (115909305827328:ℤ)
    else
      (if j.val < 8 then
      (19258776968232960:ℤ)
    else
      (3143032401215619072:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (505843332336819634176:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (3888:ℤ)
    else
      (if j.val < 13 then
      (933120:ℤ)
    else
      (188116992:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (34828517376:ℤ)
    else
      (6129819058176:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (34992:ℤ)
    else
      (122624409600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (52973744947200:ℤ)
    else
      (12713698787328000:ℤ))
    else
      (if j.val < 22 then
      (2563081675525324800:ℤ)
    else
      (if j.val < 23 then
      (474536264497260134400:ℤ)
    else
      (83518382551517783654400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (14213310194221935545548800:ℤ)
    else
      (2361596155347644675260416000:ℤ))
    else
      (if j.val < 27 then
      (1103619686400:ℤ)
    else
      (if j.val < 28 then
      (476763704524800:ℤ)
    else
      (114423289085952000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (23067735079727923200:ℤ)
    else
      (1670749536638730240000:ℤ))
    else
      (if j.val < 32 then
      (721763799827931463680000:ℤ)
    else
      (if j.val < 33 then
      (173223311958703551283200000:ℤ)
    else
      (34921819690874635938693120000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (6465525474196218310935183360000:ℤ)
    else
      (1137932483458534422724592271360000:ℤ))
    else
      (if j.val < 37 then
      (193655419003125130849130611998720000:ℤ)
    else
      (if j.val < 38 then
      (32176592695903867894932470916710400000:ℤ)
    else
      (5251219927971511240452979253607137280000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (845137513113532632581138308109948682240000:ℤ)
    else
      (15036745829748572160000:ℤ))
    else
      (if j.val < 42 then
      (6495874198451383173120000:ℤ)
    else
      (1559009807628331961548800000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (314296377217871723448238080000:ℤ)
    else
      (58189729267765964798416650240000:ℤ))
    else
      (if j.val < 46 then
      (10241392351126809804521330442240000:ℤ)
    else
      (if j.val < 47 then
      (135330712467737149440000:ℤ)
    else
      (58462867786062448558080000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (204874675519797864173666304000000:ℤ)
    else
      (88505859824552677323023843328000000:ℤ))
    else
      (if j.val < 51 then
      (21241406357892642557525722398720000000:ℤ)
    else
      (if j.val < 52 then
      (4282267521751156739597185635581952000000:ℤ)
    else
      (792831244027071304931136083387744256000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (139538298948764549667879950676242989056000000:ℤ)
    else
      (23746881421098839725297387969629715955712000000:ℤ))
    else
      (if j.val < 56 then
      (3945635682274884138972489078030783574179840000000:ℤ)
    else
      (if j.val < 57 then
      (1843872079678180777562996736000000:ℤ)
    else
      (796552738420974095907214589952000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (191172657221033783017731501588480000000:ℤ)
    else
      (38540407695760410656374670720237568000000:ℤ))
    else
      (if j.val < 61 then
      (2791404014178531800626313599490457600000000:ℤ)
    else
      (if j.val < 62 then
      (1205886534125125737870567474979877683200000000:ℤ)
    else
      (289412768190030177088936193995170643968000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (58345614067110083701129536709426401823948800000000:ℤ)
    else
      (10802273690139238353809125653630945251976806400000000:ℤ))
    else
      (if j.val < 66 then
      (1901200169464505950270406115039046364347917926400000000:ℤ)
    else
      (if j.val < 67 then
      (323549701567050467173290931577554072187209305292800000000:ℤ)
    else
      (53759027337294539161100647092885907378797853802496000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (8773473261446468791091625605558980084219809740567347200000000:ℤ)
    else
      (1412013108430443447789805156282904088848552908834838937600000000:ℤ))
    else
      (if j.val < 71 then
      (25122636127606786205636822395414118400000000:ℤ)
    else
      (if j.val < 72 then
      (10852978807126131640835107274818899148800000000:ℤ)
    else
      (2604714913710271593800425745956535795712000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (525110526603990753310165830384837616415539200000000:ℤ)
    else
      (97220463211253145184282130882678507267791257600000000:ℤ))
    else
      (if j.val < 76 then
      (17110801525180553552433655035351417279131261337600000000:ℤ)
    else
      (if j.val < 77 then
      (226103725148461075850731401558727065600000000:ℤ)
    else
      (97676809264135184767515965473370092339200000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK13L4D4
