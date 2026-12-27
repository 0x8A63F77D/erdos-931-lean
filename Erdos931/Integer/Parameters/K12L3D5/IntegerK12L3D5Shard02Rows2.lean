module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard01Rows1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow50 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (121:ℤ)
    else
      (14641:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1771561:ℤ)
    else
      (214358881:ℤ))
    else
      (if j.val < 6 then
      (25937424601:ℤ)
    else
      (3138428376721:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (379749833583241:ℤ)
    else
      (45949729863572161:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (484:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (58564:ℤ)
    else
      (7086244:ℤ))
    else
      (if j.val < 14 then
      (224811417600:ℤ)
    else
      (27202181529600:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3291463965081600:ℤ)
    else
      (if j.val < 17 then
      (398267139774873600:ℤ)
    else
      (48190323912759705600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (5831029193443924377600:ℤ)
    else
      (705554532406714849689600:ℤ))
    else
      (if j.val < 21 then
      (85372098421212496812441600:ℤ)
    else
      (899245670400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (108808726118400:ℤ)
    else
      (13165855860326400:ℤ))
    else
      (if j.val < 25 then
      (417687384159682560000:ℤ)
    else
      (50540173483321589760000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (6115360991481912360960000:ℤ)
    else
      (739958679969311395676160000:ℤ))
    else
      (if j.val < 29 then
      (89535000276286678876815360000:ℤ)
    else
      (10833735033430688144094658560000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1310881939045113265435453685760000:ℤ)
    else
      (if j.val < 32 then
      (158616714624458705117689895976960000:ℤ)
    else
      (1670749536638730240000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (202160693933286359040000:ℤ)
    else
      (24461443965927649443840000:ℤ))
    else
      (if j.val < 36 then
      (93900892946574021079597056000000:ℤ)
    else
      (11362008046535456550631243776000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1374802973630790242626380496896000000:ℤ)
    else
      (166351159809325619357792040124416000000:ℤ))
    else
      (if j.val < 40 then
      (20128490336928399942292836855054336000000:ℤ)
    else
      (2435547330768336393017433259461574656000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (294701227022968703555109424394850533376000000:ℤ)
    else
      (375603571786296084318388224000000:ℤ))
    else
      (if j.val < 44 then
      (45448032186141826202524975104000000:ℤ)
    else
      (174462750886158237539144599968153600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (21109992857225146742236496596146585600000000:ℤ)
    else
      (if j.val < 47 then
      (2554309135724242755810616088133736857600000000:ℤ)
    else
      (309071405422633373453084546664182159769600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (37397640056138638187823230146366041332121600000000:ℤ)
    else
      (4525114446792775220726610847710291001186713600000000:ℤ))
    else
      (if j.val < 51 then
      (547538848061925801707919912572945211143592345600000000:ℤ)
    else
      (697851003544632950156578399872614400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (84439971428900586968945986384586342400000000:ℤ)
    else
      (39221218345112889599092633010225525670543360000000000:ℤ))
    else
      (if j.val < 55 then
      (4745767419758659641490208594237288606135746560000000000:ℤ)
    else
      (574237857790797816620315239902711921342425333760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (69482780792686535811058144028228142482433465384960000000000:ℤ)
    else
      (8407416475915070833138035427415605240374449311580160000000000:ℤ))
    else
      (if j.val < 59 then
      (1017297393585723570809702286717288234085308366701199360000000000:ℤ)
    else
      (156884873380451558396370532040902102682173440000000000:ℤ)))))))
def rowRow51 (j : Fin 60) : ℤ :=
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
      (484:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (58564:ℤ)
    else
      (7086244:ℤ))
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
      (449622835200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (54404363059200:ℤ)
    else
      (6582927930163200:ℤ))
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
      (417687384159682560000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (50540173483321589760000:ℤ)
    else
      (6115360991481912360960000:ℤ))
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
      (46950446473287010539798528000000:ℤ))
    else
      (if j.val < 44 then
      (5681004023267728275315621888000000:ℤ)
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
      (43615687721539559384786149992038400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (5277498214306286685559124149036646400000000:ℤ)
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
      (4902652293139111199886579126278190708817920000000000:ℤ)))))))
def rowRow52 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (22:ℤ)
    else
      (5324:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (966306:ℤ)
    else
      (155897368:ℤ))
    else
      (if j.val < 6 then
      (23579476910:ℤ)
    else
      (3423740047332:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (483317970015034:ℤ)
    else
      (66835970710650416:ℤ))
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
      (-20437401600:ℤ)
    else
      (-7418776780800:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-1496119984128000:ℤ)
    else
      (if j.val < 17 then
      (-253442725311283200:ℤ)
    else
      (-39428446837712486400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-5831029193443924377600:ℤ)
    else
      (-833837174662481185996800:ℤ))
    else
      (if j.val < 21 then
      (-116416497847107950198784000:ℤ)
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
      (9189122451513016320000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2223767633266149949440000:ℤ)
    else
      (403613825437806215823360000:ℤ))
    else
      (if j.val < 29 then
      (65116363837299402819502080000:ℤ)
    else
      (9848850030391534676449689600000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1430053024412850835020494929920000:ℤ)
    else
      (if j.val < 32 then
      (201875818612947442877059867607040000:ℤ)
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
      (-8536444813324911007236096000000:ℤ)
    else
      (-3098729467236942695626702848000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-624910442559450110284718407680000000:ℤ)
    else
      (-105859828969570848682231298260992000000:ℤ))
    else
      (if j.val < 40 then
      (-16468764821123236316421411972317184000000:ℤ)
    else
      (-2435547330768336393017433259461574656000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-348283268299872104201492956103005175808000000:ℤ)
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
      (3838180519495481225861181199299379200000000:ℤ)
    else
      (if j.val < 47 then
      (928839685717906456658405850230449766400000000:ℤ)
    else
      (168584402957800021883500661816826632601600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (27198283677191736863871440106448030059724800000000:ℤ)
    else
      (4113740406175250200660555316100264546533376000000000:ℤ))
    else
      (if j.val < 51 then
      (597315106976646329135912631897758412156646195200000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-3565565304101171781735693910020502333685760000000000:ℤ))
    else
      (if j.val < 55 then
      (-1294300205388725356770056889337442347127930880000000000:ℤ)
    else
      (-261017208086726280281961472683050873337466060800000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-44216315049891431879764273472508817943366750699520000000000:ℤ)
    else
      (-6878795298475967045294756258794586105760913073111040000000000:ℤ))
    else
      (if j.val < 59 then
      (-1017297393585723570809702286717288234085308366701199360000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow53 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (22:ℤ)
    else
      (5324:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (966306:ℤ)
    else
      (155897368:ℤ))
    else
      (if j.val < 6 then
      (23579476910:ℤ)
    else
      (3423740047332:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (483317970015034:ℤ)
    else
      (66835970710650416:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (88:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (21296:ℤ)
    else
      (3865224:ℤ))
    else
      (if j.val < 14 then
      (10218700800:ℤ)
    else
      (3709388390400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (748059992064000:ℤ)
    else
      (if j.val < 17 then
      (126721362655641600:ℤ)
    else
      (19714223418856243200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (2915514596721962188800:ℤ)
    else
      (416918587331240592998400:ℤ))
    else
      (if j.val < 21 then
      (58208248923553975099392000:ℤ)
    else
      (40874803200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (14837553561600:ℤ)
    else
      (2992239968256000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (2297280612878254080000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (555941908316537487360000:ℤ)
    else
      (100903456359451553955840000:ℤ))
    else
      (if j.val < 29 then
      (16279090959324850704875520000:ℤ)
    else
      (2462212507597883669112422400000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (357513256103212708755123732480000:ℤ)
    else
      (if j.val < 32 then
      (50468954653236860719264966901760000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (9189122451513016320000:ℤ)
    else
      (2223767633266149949440000:ℤ))
    else
      (if j.val < 36 then
      (1067055601665613875904512000000:ℤ)
    else
      (387341183404617836953337856000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (78113805319931263785589800960000000:ℤ)
    else
      (13232478621196356085278912282624000000:ℤ))
    else
      (if j.val < 40 then
      (2058595602640404539552676496539648000000:ℤ)
    else
      (304443416346042049127179157432696832000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (43535408537484013025186619512875646976000000:ℤ)
    else
      (4268222406662455503618048000000:ℤ))
    else
      (if j.val < 44 then
      (1549364733618471347813351424000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (239886282468467576616323824956211200000000:ℤ)
    else
      (if j.val < 47 then
      (58052480357369153541150365639403110400000000:ℤ)
    else
      (10536525184862501367718791363551664537600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1699892729824483553991965006653001878732800000000:ℤ)
    else
      (257108775385953137541284707256266534158336000000000:ℤ))
    else
      (if j.val < 51 then
      (37332194186040395570994539493609900759790387200000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (959545129873870306465295299824844800000000:ℤ)
    else
      (111423915753161618179240434688140697927680000000000:ℤ))
    else
      (if j.val < 55 then
      (40446881418397667399064277791795073347747840000000000:ℤ)
    else
      (8156787752710196258811296021345339791795814400000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1381759845309107246242633546015900560730210959360000000000:ℤ)
    else
      (214962353077373970165461133087330815805028533534720000000000:ℤ))
    else
      (if j.val < 59 then
      (31790543549553861587803196459915257315165886459412480000000000:ℤ)
    else
      (445695663012646472716961738752562791710720000000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK12L3D5
