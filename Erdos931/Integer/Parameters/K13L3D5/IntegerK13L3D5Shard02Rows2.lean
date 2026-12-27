module
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5Shard01Rows1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L3D5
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
      (12:ℤ)
    else
      (if j.val < 2 then
      (1728:ℤ)
    else
      (248832:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (35831808:ℤ)
    else
      (5159780352:ℤ))
    else
      (if j.val < 6 then
      (743008370688:ℤ)
    else
      (106993205379072:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ))
    else
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (48:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6912:ℤ)
    else
      (995328:ℤ))
    else
      (if j.val < 14 then
      (143327232:ℤ)
    else
      (20639121408:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2942985830400:ℤ)
    else
      (if j.val < 17 then
      (423789959577600:ℤ)
    else
      (61025754179174400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (8787708601801113600:ℤ)
    else
      (1265430038659360358400:ℤ))
    else
      (if j.val < 21 then
      (182221925566947891609600:ℤ)
    else
      (26239957281640496391782400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (3778553848556231480416665600:ℤ)
    else
      (544111754192097333179999846400:ℤ))
    else
      (if j.val < 25 then
      (11771943321600:ℤ)
    else
      (1695159838310400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (244103016716697600:ℤ)
    else
      (35150834407204454400:ℤ))
    else
      (if j.val < 29 then
      (721763799827931463680000:ℤ)
    else
      (103933987175222130769920000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (14966494153231986830868480000:ℤ)
    else
      (if j.val < 32 then
      (2155175158065406103645061120000:ℤ)
    else
      (310345222761418478924888801280000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (44689712077644260965183987384320000:ℤ)
    else
      (6435318539180773578986494183342080000:ℤ))
    else
      (if j.val < 36 then
      (926685869642031395374055162401259520000:ℤ)
    else
      (2887055199311725854720000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (415735948700888523079680000:ℤ)
    else
      (59865976612927947323473920000:ℤ))
    else
      (if j.val < 40 then
      (177011719649105354646047686656000000:ℤ)
    else
      (25489687629471171069030866878464000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (3670515018643848633940444830498816000000:ℤ)
    else
      (528554162684714203287424055591829504000000:ℤ))
    else
      (if j.val < 44 then
      (76111799426598845273389064005223448576000000:ℤ)
    else
      (10960099117430233719368025216752176594944000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1578254272909953655588995631212313429671936000000:ℤ)
    else
      (if j.val < 47 then
      (708046878596421418584190746624000000:ℤ)
    else
      (101958750517884684276123467513856000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (43411915228504526563340429099275596595200000000:ℤ)
    else
      (6251315792904651825121021790295685909708800000000:ℤ))
    else
      (if j.val < 51 then
      (900189474178269862817427137802578770998067200000000:ℤ)
    else
      (129627284281670860245709507843571343023721676800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (18666328936560603875382169129474273395415921459200000000:ℤ)
    else
      (2687951366864726958055032354644295368939892690124800000000:ℤ))
    else
      (if j.val < 55 then
      (173647660914018106253361716397102386380800000000:ℤ)
    else
      (10646720949001233321514274244218659640348340387840000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1533127816656177598298055491167486988210161015848960000000000:ℤ)
    else
      (220770405598489574154919990728118126302263186282250240000000000:ℤ))
    else
      (if j.val < 59 then
      (31790938406182498678308478664849010187525898824644034560000000000:ℤ)
    else
      (4577895130490279809676420927738257467003729430748740976640000000000:ℤ)))))))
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
      (12:ℤ)
    else
      (if j.val < 17 then
      (1728:ℤ)
    else
      (248832:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (35831808:ℤ)
    else
      (5159780352:ℤ))
    else
      (if j.val < 21 then
      (743008370688:ℤ)
    else
      (106993205379072:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ))
    else
      (if j.val < 25 then
      (48:ℤ)
    else
      (6912:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (995328:ℤ)
    else
      (143327232:ℤ))
    else
      (if j.val < 29 then
      (5885971660800:ℤ)
    else
      (847579919155200:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (122051508358348800:ℤ)
    else
      (if j.val < 32 then
      (17575417203602227200:ℤ)
    else
      (2530860077318720716800:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (364443851133895783219200:ℤ)
    else
      (52479914563280992783564800:ℤ))
    else
      (if j.val < 36 then
      (7557107697112462960833331200:ℤ)
    else
      (23543886643200:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (3390319676620800:ℤ)
    else
      (488206033433395200:ℤ))
    else
      (if j.val < 40 then
      (2165291399483794391040000:ℤ)
    else
      (311801961525666392309760000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (44899482459695960492605440000:ℤ)
    else
      (6465525474196218310935183360000:ℤ))
    else
      (if j.val < 44 then
      (931035668284255436774666403840000:ℤ)
    else
      (134069136232932782895551962152960000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (19305955617542320736959482550026240000:ℤ)
    else
      (if j.val < 47 then
      (8661165597935177564160000:ℤ)
    else
      (1247207846102665569239040000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (708046878596421418584190746624000000:ℤ)
    else
      (101958750517884684276123467513856000000:ℤ))
    else
      (if j.val < 51 then
      (14682060074575394535761779321995264000000:ℤ)
    else
      (2114216650738856813149696222367318016000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (304447197706395381093556256020893794304000000:ℤ)
    else
      (43840396469720934877472100867008706379776000000:ℤ))
    else
      (if j.val < 55 then
      (2832187514385685674336762986496000000:ℤ)
    else
      (217059576142522632816702145496377982976000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (31256578964523259125605108951478429548544000000000:ℤ)
    else
      (4500947370891349314087135689012893854990336000000000:ℤ))
    else
      (if j.val < 59 then
      (648136421408354301228547539217856715118608384000000000:ℤ)
    else
      (93331644682803019376910845647371366977079607296000000000:ℤ)))))))
def rowRow52 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (if j.val < 2 then
      (1728:ℤ)
    else
      (248832:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (35831808:ℤ)
    else
      (5159780352:ℤ))
    else
      (if j.val < 6 then
      (743008370688:ℤ)
    else
      (106993205379072:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ))
    else
      (if j.val < 10 then
      (319479999370622926848:ℤ)
    else
      (48:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6912:ℤ)
    else
      (995328:ℤ))
    else
      (if j.val < 14 then
      (143327232:ℤ)
    else
      (20639121408:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (5885971660800:ℤ)
    else
      (if j.val < 17 then
      (847579919155200:ℤ)
    else
      (122051508358348800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (17575417203602227200:ℤ)
    else
      (2530860077318720716800:ℤ))
    else
      (if j.val < 21 then
      (364443851133895783219200:ℤ)
    else
      (52479914563280992783564800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (7557107697112462960833331200:ℤ)
    else
      (1088223508384194666359999692800:ℤ))
    else
      (if j.val < 25 then
      (23543886643200:ℤ)
    else
      (3390319676620800:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (488206033433395200:ℤ)
    else
      (70301668814408908800:ℤ))
    else
      (if j.val < 29 then
      (2887055199311725854720000:ℤ)
    else
      (415735948700888523079680000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (59865976612927947323473920000:ℤ)
    else
      (if j.val < 32 then
      (8620700632261624414580244480000:ℤ)
    else
      (1241380891045673915699555205120000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (178758848310577043860735949537280000:ℤ)
    else
      (25741274156723094315945976733368320000:ℤ))
    else
      (if j.val < 36 then
      (3706743478568125581496220649605038080000:ℤ)
    else
      (11548220797246903418880000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1662943794803554092318720000:ℤ)
    else
      (239463906451711789293895680000:ℤ))
    else
      (if j.val < 40 then
      (1416093757192842837168381493248000000:ℤ)
    else
      (203917501035769368552246935027712000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (29364120149150789071523558643990528000000:ℤ)
    else
      (4228433301477713626299392444734636032000000:ℤ))
    else
      (if j.val < 44 then
      (608894395412790762187112512041787588608000000:ℤ)
    else
      (87680792939441869754944201734017412759552000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (12626034183279629244711965049698507437375488000000:ℤ)
    else
      (if j.val < 47 then
      (5664375028771371348673525972992000000:ℤ)
    else
      (815670004143077474208987740110848000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (694590643656072425013446865588409545523200000000:ℤ)
    else
      (100021052686474429201936348644730974555340800000000:ℤ))
    else
      (if j.val < 51 then
      (14403031586852317805078834204841260335969075200000000:ℤ)
    else
      (2074036548506733763931352125497141488379546828800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (298661262984969662006114706071588374326654743347200000000:ℤ)
    else
      (43007221869835631328880517674308725903038283041996800000000:ℤ))
    else
      (if j.val < 55 then
      (2778362574624289700053787462353638182092800000000:ℤ)
    else
      (340695070368039466288456775814997108491146892410880000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (49060090132997683145537775717359583622725152507166720000000000:ℤ)
    else
      (7064652979151666372957439703299780041672421961032007680000000000:ℤ))
    else
      (if j.val < 59 then
      (1017310028997839957705871317275168326000828762388609105920000000000:ℤ)
    else
      (146492644175688953909645469687624238944119341783959711252480000000000:ℤ)))))))
def rowRow53 (j : Fin 60) : ℤ :=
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
      (48:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6912:ℤ)
    else
      (995328:ℤ))
    else
      (if j.val < 14 then
      (143327232:ℤ)
    else
      (20639121408:ℤ)))))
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
      (11771943321600:ℤ)
    else
      (1695159838310400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (244103016716697600:ℤ)
    else
      (35150834407204454400:ℤ))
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
      (2887055199311725854720000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (415735948700888523079680000:ℤ)
    else
      (59865976612927947323473920000:ℤ))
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
      (708046878596421418584190746624000000:ℤ)
    else
      (101958750517884684276123467513856000000:ℤ)))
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
      (173647660914018106253361716397102386380800000000:ℤ)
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
def rowRow54 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (432:ℤ)
    else
      (103680:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (20901888:ℤ)
    else
      (3869835264:ℤ))
    else
      (if j.val < 6 then
      (681091006464:ℤ)
    else
      (115909305827328:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (19258776968232960:ℤ)
    else
      (3143032401215619072:ℤ))
    else
      (if j.val < 10 then
      (505843332336819634176:ℤ)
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
      (-490497638400:ℤ)
    else
      (if j.val < 17 then
      (-211894979788800:ℤ)
    else
      (-50854795149312000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-10252326702101299200:ℤ)
    else
      (-1898145057989040537600:ℤ))
    else
      (if j.val < 21 then
      (-334073530206071134617600:ℤ)
    else
      (-56853240776887742182195200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-9446384621390578701041664000:ℤ)
    else
      (-1541649970210942444009999564800:ℤ))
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
      (240587933275977154560000:ℤ)
    else
      (103933987175222130769920000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (24944156922053311384780800000:ℤ)
    else
      (if j.val < 32 then
      (5028742035485947575171809280000:ℤ)
    else
      (931035668284255436774666403840000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (163862277618028956872341287075840000:ℤ)
    else
      (27886380336450018842274808127815680000:ℤ))
    else
      (if j.val < 36 then
      (4633429348210156976870275812006297600000:ℤ)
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
      (-118007813099403569764031791104000000:ℤ)
    else
      (-50979375258942342138061733756928000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-12235050062146162113134816101662720000000:ℤ)
    else
      (-2466586092528666282007978926095204352000000:ℤ))
    else
      (if j.val < 44 then
      (-456670796559593071640334384031340691456000000:ℤ)
    else
      (-80374060194488380608698851589515961696256000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-13678203698552931681771295470506716390490112000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (57882553638006035417787238799034128793600000000:ℤ)
    else
      (25005263171618607300484087161182743638835200000000:ℤ))
    else
      (if j.val < 51 then
      (6001263161188465752116180918683858473320448000000000:ℤ)
    else
      (1209854653295594695626622073206665868221402316800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (223995947238727246504586029553691280744991057510400000000:ℤ)
    else
      (39423286714015995384807141201449665411118426121830400000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-28391255864003288857371397984583092374262241034240000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-12265022533249420786384443929339895905681288126791680000000000:ℤ)
    else
      (-2943605407979860988732266543041575017363509150430003200000000000:ℤ))
    else
      (if j.val < 59 then
      (-593430850248739975328424935077181523500483444726688645120000000000:ℤ)
    else
      (-109869483131766715432234102265718179208089506337969783439360000000000:ℤ)))))))
def rowRow55 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (432:ℤ)
    else
      (103680:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (20901888:ℤ)
    else
      (3869835264:ℤ))
    else
      (if j.val < 6 then
      (681091006464:ℤ)
    else
      (115909305827328:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (19258776968232960:ℤ)
    else
      (3143032401215619072:ℤ))
    else
      (if j.val < 10 then
      (505843332336819634176:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1728:ℤ)
    else
      (414720:ℤ))
    else
      (if j.val < 14 then
      (83607552:ℤ)
    else
      (15479341056:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (245248819200:ℤ)
    else
      (if j.val < 17 then
      (105947489894400:ℤ)
    else
      (25427397574656000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (5126163351050649600:ℤ)
    else
      (949072528994520268800:ℤ))
    else
      (if j.val < 21 then
      (167036765103035567308800:ℤ)
    else
      (28426620388443871091097600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (4723192310695289350520832000:ℤ)
    else
      (770824985105471222004999782400:ℤ))
    else
      (if j.val < 25 then
      (980995276800:ℤ)
    else
      (423789959577600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (101709590298624000:ℤ)
    else
      (20504653404202598400:ℤ))
    else
      (if j.val < 29 then
      (60146983318994288640000:ℤ)
    else
      (25983496793805532692480000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (6236039230513327846195200000:ℤ)
    else
      (if j.val < 32 then
      (1257185508871486893792952320000:ℤ)
    else
      (232758917071063859193666600960000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (40965569404507239218085321768960000:ℤ)
    else
      (6971595084112504710568702031953920000:ℤ))
    else
      (if j.val < 36 then
      (1158357337052539244217568953001574400000:ℤ)
    else
      (240587933275977154560000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (103933987175222130769920000:ℤ)
    else
      (24944156922053311384780800000:ℤ))
    else
      (if j.val < 40 then
      (14750976637425446220503973888000000:ℤ)
    else
      (6372421907367792767257716719616000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1529381257768270264141852012707840000000:ℤ)
    else
      (308323261566083285250997365761900544000000:ℤ))
    else
      (if j.val < 44 then
      (57083849569949133955041798003917586432000000:ℤ)
    else
      (10046757524311047576087356448689495212032000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1709775462319116460221411933813339548811264000000:ℤ)
    else
      (if j.val < 47 then
      (59003906549701784882015895552000000:ℤ)
    else
      (25489687629471171069030866878464000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (3617659602375377213611702424939633049600000000:ℤ)
    else
      (1562828948226162956280255447573921477427200000000:ℤ))
    else
      (if j.val < 51 then
      (375078947574279109507261307417741154582528000000000:ℤ)
    else
      (75615915830974668476663879575416616763837644800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (13999746702420452906536626847105705046561941094400000000:ℤ)
    else
      (2463955419625999711550446325090604088194901632614400000000:ℤ))
    else
      (if j.val < 55 then
      (14470638409501508854446809699758532198400000000:ℤ)
    else
      (887226745750102776792856187018221636695695032320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (383281954164044399574513872791871747052540253962240000000000:ℤ)
    else
      (91987668999370655897883329470049219292609660950937600000000000:ℤ))
    else
      (if j.val < 59 then
      (18544714070273124229013279221161922609390107647709020160000000000:ℤ)
    else
      (3433421347867709857257315695803693100252797073061555732480000000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK13L3D5
