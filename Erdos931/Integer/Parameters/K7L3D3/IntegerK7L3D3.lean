module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Frozen ordinary 7+3, integer slope 3: exact original matrix
and Q full row cover, true mod pivot/kernel, all projective points. -/
namespace Conjectures.Erdos.P931.IntegerK7L3D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def cols : Fin 30→Col 5 := fun i =>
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
      ⟨1,2,0,by decide⟩)
    else
      (if i.val < 6 then
      ⟨1,0,1,by decide⟩
    else
      ⟨3,0,1,by decide⟩)))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      ⟨5,0,1,by decide⟩
    else
      ⟨7,0,1,by decide⟩)
    else
      (if i.val < 10 then
      ⟨1,2,1,by decide⟩
    else
      ⟨1,0,2,by decide⟩))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      ⟨3,0,2,by decide⟩
    else
      ⟨5,0,2,by decide⟩)
    else
      (if i.val < 14 then
      ⟨7,0,2,by decide⟩
    else
      ⟨1,2,2,by decide⟩))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      ⟨1,0,3,by decide⟩
    else
      (if i.val < 17 then
      ⟨3,0,3,by decide⟩
    else
      ⟨5,0,3,by decide⟩))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      ⟨7,0,3,by decide⟩
    else
      ⟨1,2,3,by decide⟩)
    else
      (if i.val < 21 then
      ⟨1,0,4,by decide⟩
    else
      ⟨3,0,4,by decide⟩)))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      ⟨5,0,4,by decide⟩
    else
      ⟨7,0,4,by decide⟩)
    else
      (if i.val < 25 then
      ⟨1,2,4,by decide⟩
    else
      ⟨1,0,5,by decide⟩))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      ⟨3,0,5,by decide⟩
    else
      ⟨5,0,5,by decide⟩)
    else
      (if i.val < 29 then
      ⟨7,0,5,by decide⟩
    else
      ⟨1,2,5,by decide⟩)))))
def rowRow0 (j : Fin 30) : ℤ :=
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
      (576:ℤ)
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
      (331776:ℤ)))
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
      (191102976:ℤ)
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
      (110075314176:ℤ)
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
      (63403380965376:ℤ)))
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
def rowRow1 (j : Fin 30) : ℤ :=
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
      (4:ℤ))
    else
      (if j.val < 6 then
      (-288:ℤ)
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
      (-1152:ℤ)
    else
      (82944:ℤ)))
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
      (331776:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-23887872:ℤ)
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
      (-95551488:ℤ))
    else
      (if j.val < 21 then
      (6879707136:ℤ)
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
      (27518828544:ℤ)
    else
      (-1981355655168:ℤ)))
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
      (-7925422620672:ℤ))))))
def rowRow2 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (-1536:ℤ)
    else
      (-6144:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-24576:ℤ)
    else
      (-98304:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (1179648:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4718592:ℤ)
    else
      (18874368:ℤ))
    else
      (if j.val < 14 then
      (75497472:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-905969664:ℤ)
    else
      (if j.val < 17 then
      (-3623878656:ℤ)
    else
      (-14495514624:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-57982058496:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (695784701952:ℤ)
    else
      (2783138807808:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (11132555231232:ℤ)
    else
      (44530220924928:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (-534362651099136:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-2137450604396544:ℤ)
    else
      (-8549802417586176:ℤ))
    else
      (if j.val < 29 then
      (-34199209670344704:ℤ)
    else
      (0:ℤ))))))
def rowRow3 (j : Fin 30) : ℤ :=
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
      (2:ℤ)
    else
      (8:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (32:ℤ)
    else
      (128:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (-3072:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (-12288:ℤ)
    else
      (-49152:ℤ))
    else
      (if j.val < 14 then
      (-196608:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3538944:ℤ)
    else
      (if j.val < 17 then
      (14155776:ℤ)
    else
      (56623104:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (226492416:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (-3623878656:ℤ)
    else
      (-14495514624:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-57982058496:ℤ)
    else
      (-231928233984:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (3478923509760:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (13915694039040:ℤ)
    else
      (55662776156160:ℤ))
    else
      (if j.val < 29 then
      (222651104624640:ℤ)
    else
      (0:ℤ))))))
def rowRow4 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (-3072:ℤ)
    else
      (-12288:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-49152:ℤ)
    else
      (-196608:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (4718592:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (18874368:ℤ)
    else
      (75497472:ℤ))
    else
      (if j.val < 14 then
      (301989888:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-7247757312:ℤ)
    else
      (if j.val < 17 then
      (-28991029248:ℤ)
    else
      (-115964116992:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-463856467968:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (11132555231232:ℤ)
    else
      (44530220924928:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (178120883699712:ℤ)
    else
      (712483534798848:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (-17099604835172352:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-68398419340689408:ℤ)
    else
      (-273593677362757632:ℤ))
    else
      (if j.val < 29 then
      (-1094374709451030528:ℤ)
    else
      (0:ℤ))))))
def rowRow5 (j : Fin 30) : ℤ :=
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
      (8:ℤ))
    else
      (if j.val < 6 then
      (768:ℤ)
    else
      (3072:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (12288:ℤ)
    else
      (49152:ℤ))
    else
      (if j.val < 10 then
      (3072:ℤ)
    else
      (294912:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1179648:ℤ)
    else
      (4718592:ℤ))
    else
      (if j.val < 14 then
      (18874368:ℤ)
    else
      (1179648:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (113246208:ℤ)
    else
      (if j.val < 17 then
      (452984832:ℤ)
    else
      (1811939328:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (7247757312:ℤ)
    else
      (452984832:ℤ))
    else
      (if j.val < 21 then
      (43486543872:ℤ)
    else
      (173946175488:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (695784701952:ℤ)
    else
      (2783138807808:ℤ))
    else
      (if j.val < 25 then
      (173946175488:ℤ)
    else
      (16698832846848:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (66795331387392:ℤ)
    else
      (267181325549568:ℤ))
    else
      (if j.val < 29 then
      (1068725302198272:ℤ)
    else
      (66795331387392:ℤ))))))
def rowRow6 (j : Fin 30) : ℤ :=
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
      (2:ℤ)
    else
      (8:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (32:ℤ)
    else
      (128:ℤ))
    else
      (if j.val < 10 then
      (8:ℤ)
    else
      (1536:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (6144:ℤ)
    else
      (24576:ℤ))
    else
      (if j.val < 14 then
      (98304:ℤ)
    else
      (6144:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (884736:ℤ)
    else
      (if j.val < 17 then
      (3538944:ℤ)
    else
      (14155776:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (56623104:ℤ)
    else
      (3538944:ℤ))
    else
      (if j.val < 21 then
      (452984832:ℤ)
    else
      (1811939328:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (7247757312:ℤ)
    else
      (28991029248:ℤ))
    else
      (if j.val < 25 then
      (1811939328:ℤ)
    else
      (217432719360:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (869730877440:ℤ)
    else
      (3478923509760:ℤ))
    else
      (if j.val < 29 then
      (13915694039040:ℤ)
    else
      (869730877440:ℤ))))))
def rowRow7 (j : Fin 30) : ℤ :=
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
      (8:ℤ))
    else
      (if j.val < 6 then
      (1536:ℤ)
    else
      (6144:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (24576:ℤ)
    else
      (98304:ℤ))
    else
      (if j.val < 10 then
      (6144:ℤ)
    else
      (1179648:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4718592:ℤ)
    else
      (18874368:ℤ))
    else
      (if j.val < 14 then
      (75497472:ℤ)
    else
      (4718592:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (905969664:ℤ)
    else
      (if j.val < 17 then
      (3623878656:ℤ)
    else
      (14495514624:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (57982058496:ℤ)
    else
      (3623878656:ℤ))
    else
      (if j.val < 21 then
      (695784701952:ℤ)
    else
      (2783138807808:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (11132555231232:ℤ)
    else
      (44530220924928:ℤ))
    else
      (if j.val < 25 then
      (2783138807808:ℤ)
    else
      (534362651099136:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2137450604396544:ℤ)
    else
      (8549802417586176:ℤ))
    else
      (if j.val < 29 then
      (34199209670344704:ℤ)
    else
      (2137450604396544:ℤ))))))
def rowRow8 (j : Fin 30) : ℤ :=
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
      (8:ℤ))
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
      (3072:ℤ)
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
      (1179648:ℤ)))))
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
      (452984832:ℤ))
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
      (173946175488:ℤ)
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
      (66795331387392:ℤ))))))
def rowRow9 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (-768:ℤ)
    else
      (-9216:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-61440:ℤ)
    else
      (-344064:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (589824:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (7077888:ℤ)
    else
      (47185920:ℤ))
    else
      (if j.val < 14 then
      (264241152:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-452984832:ℤ)
    else
      (if j.val < 17 then
      (-5435817984:ℤ)
    else
      (-36238786560:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-202937204736:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (347892350976:ℤ)
    else
      (4174708211712:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (27831388078080:ℤ)
    else
      (155855773237248:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (-267181325549568:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-3206175906594816:ℤ)
    else
      (-21374506043965440:ℤ))
    else
      (if j.val < 29 then
      (-119697233846206464:ℤ)
    else
      (0:ℤ))))))
def rowRow10 (j : Fin 30) : ℤ :=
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
      (4:ℤ))
    else
      (if j.val < 6 then
      (384:ℤ)
    else
      (4608:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (30720:ℤ)
    else
      (172032:ℤ))
    else
      (if j.val < 10 then
      (1536:ℤ)
    else
      (147456:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1769472:ℤ)
    else
      (11796480:ℤ))
    else
      (if j.val < 14 then
      (66060288:ℤ)
    else
      (589824:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (56623104:ℤ)
    else
      (if j.val < 17 then
      (679477248:ℤ)
    else
      (4529848320:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (25367150592:ℤ)
    else
      (226492416:ℤ))
    else
      (if j.val < 21 then
      (21743271936:ℤ)
    else
      (260919263232:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1739461754880:ℤ)
    else
      (9740985827328:ℤ))
    else
      (if j.val < 25 then
      (86973087744:ℤ)
    else
      (8349416423424:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (100192997081088:ℤ)
    else
      (667953313873920:ℤ))
    else
      (if j.val < 29 then
      (3740538557693952:ℤ)
    else
      (33397665693696:ℤ))))))
def rowRow11 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (7680:ℤ)
    else
      (122880:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1966080:ℤ)
    else
      (31457280:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (14745600:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (235929600:ℤ)
    else
      (3774873600:ℤ))
    else
      (if j.val < 14 then
      (60397977600:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (28311552000:ℤ)
    else
      (if j.val < 17 then
      (452984832000:ℤ)
    else
      (7247757312000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (115964116992000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (54358179840000:ℤ)
    else
      (869730877440000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (13915694039040000:ℤ)
    else
      (222651104624640000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (104367705292800000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1669883284684800000:ℤ)
    else
      (26718132554956800000:ℤ))
    else
      (if j.val < 29 then
      (427490120879308800000:ℤ)
    else
      (0:ℤ))))))
def rowRow12 (j : Fin 30) : ℤ :=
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
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1024:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (15360:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (245760:ℤ)
    else
      (3932160:ℤ))
    else
      (if j.val < 14 then
      (62914560:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (44236800:ℤ)
    else
      (if j.val < 17 then
      (707788800:ℤ)
    else
      (11324620800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (181193932800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (113246208000:ℤ)
    else
      (1811939328000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (28991029248000:ℤ)
    else
      (463856467968000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (271790899200000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (4348654387200000:ℤ)
    else
      (69578470195200000:ℤ))
    else
      (if j.val < 29 then
      (1113255523123200000:ℤ)
    else
      (0:ℤ))))))
def rowRow13 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (15360:ℤ)
    else
      (245760:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (3932160:ℤ)
    else
      (62914560:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (58982400:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (943718400:ℤ)
    else
      (15099494400:ℤ))
    else
      (if j.val < 14 then
      (241591910400:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (226492416000:ℤ)
    else
      (if j.val < 17 then
      (3623878656000:ℤ)
    else
      (57982058496000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (927712935936000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (869730877440000:ℤ)
    else
      (13915694039040000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (222651104624640000:ℤ)
    else
      (3562417673994240000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (3339766569369600000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (53436265109913600000:ℤ)
    else
      (854980241758617600000:ℤ))
    else
      (if j.val < 29 then
      (13679683868137881600000:ℤ)
    else
      (0:ℤ))))))
def rowRow14 (j : Fin 30) : ℤ :=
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
      (16:ℤ))
    else
      (if j.val < 6 then
      (-3840:ℤ)
    else
      (-61440:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-983040:ℤ)
    else
      (-15728640:ℤ))
    else
      (if j.val < 10 then
      (-15360:ℤ)
    else
      (3686400:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (58982400:ℤ)
    else
      (943718400:ℤ))
    else
      (if j.val < 14 then
      (15099494400:ℤ)
    else
      (14745600:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-3538944000:ℤ)
    else
      (if j.val < 17 then
      (-56623104000:ℤ)
    else
      (-905969664000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-14495514624000:ℤ)
    else
      (-14155776000:ℤ))
    else
      (if j.val < 21 then
      (3397386240000:ℤ)
    else
      (54358179840000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (869730877440000:ℤ)
    else
      (13915694039040000:ℤ))
    else
      (if j.val < 25 then
      (13589544960000:ℤ)
    else
      (-3261490790400000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-52183852646400000:ℤ)
    else
      (-834941642342400000:ℤ))
    else
      (if j.val < 29 then
      (-13359066277478400000:ℤ)
    else
      (-13045963161600000:ℤ))))))
def rowRow15 (j : Fin 30) : ℤ :=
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
      (4:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1024:ℤ)
    else
      (16384:ℤ))
    else
      (if j.val < 10 then
      (16:ℤ)
    else
      (-7680:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (-122880:ℤ)
    else
      (-1966080:ℤ))
    else
      (if j.val < 14 then
      (-31457280:ℤ)
    else
      (-30720:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (11059200:ℤ)
    else
      (if j.val < 17 then
      (176947200:ℤ)
    else
      (2831155200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (45298483200:ℤ)
    else
      (44236800:ℤ))
    else
      (if j.val < 21 then
      (-14155776000:ℤ)
    else
      (-226492416000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-3623878656000:ℤ)
    else
      (-57982058496000:ℤ))
    else
      (if j.val < 25 then
      (-56623104000:ℤ)
    else
      (16986931200000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (271790899200000:ℤ)
    else
      (4348654387200000:ℤ))
    else
      (if j.val < 29 then
      (69578470195200000:ℤ)
    else
      (67947724800000:ℤ))))))
def rowRow16 (j : Fin 30) : ℤ :=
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
      (16:ℤ))
    else
      (if j.val < 6 then
      (-7680:ℤ)
    else
      (-122880:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-1966080:ℤ)
    else
      (-31457280:ℤ))
    else
      (if j.val < 10 then
      (-30720:ℤ)
    else
      (14745600:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (235929600:ℤ)
    else
      (3774873600:ℤ))
    else
      (if j.val < 14 then
      (60397977600:ℤ)
    else
      (58982400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-28311552000:ℤ)
    else
      (if j.val < 17 then
      (-452984832000:ℤ)
    else
      (-7247757312000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-115964116992000:ℤ)
    else
      (-113246208000:ℤ))
    else
      (if j.val < 21 then
      (54358179840000:ℤ)
    else
      (869730877440000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (13915694039040000:ℤ)
    else
      (222651104624640000:ℤ))
    else
      (if j.val < 25 then
      (217432719360000:ℤ)
    else
      (-104367705292800000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-1669883284684800000:ℤ)
    else
      (-26718132554956800000:ℤ))
    else
      (if j.val < 29 then
      (-427490120879308800000:ℤ)
    else
      (-417470821171200000:ℤ))))))
def rowRow17 (j : Fin 30) : ℤ :=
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
      (16:ℤ))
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
      (-15360:ℤ)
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
      (14745600:ℤ)))))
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
      (-14155776000:ℤ))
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
      (13589544960000:ℤ)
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
      (-13045963161600000:ℤ))))))
def rowRow18 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (1920:ℤ)
    else
      (92160:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (2457600:ℤ)
    else
      (55050240:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (3686400:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (176947200:ℤ)
    else
      (4718592000:ℤ))
    else
      (if j.val < 14 then
      (105696460800:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (7077888000:ℤ)
    else
      (if j.val < 17 then
      (339738624000:ℤ)
    else
      (9059696640000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (202937204736000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (13589544960000:ℤ)
    else
      (652298158080000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (17394617548800000:ℤ)
    else
      (389639433093120000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (26091926323200000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1252412463513600000:ℤ)
    else
      (33397665693696000000:ℤ))
    else
      (if j.val < 29 then
      (748107711538790400000:ℤ)
    else
      (0:ℤ))))))
def rowRow19 (j : Fin 30) : ℤ :=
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
      (4:ℤ))
    else
      (if j.val < 6 then
      (-960:ℤ)
    else
      (-46080:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-1228800:ℤ)
    else
      (-27525120:ℤ))
    else
      (if j.val < 10 then
      (-3840:ℤ)
    else
      (921600:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (44236800:ℤ)
    else
      (1179648000:ℤ))
    else
      (if j.val < 14 then
      (26424115200:ℤ)
    else
      (3686400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-884736000:ℤ)
    else
      (if j.val < 17 then
      (-42467328000:ℤ)
    else
      (-1132462080000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-25367150592000:ℤ)
    else
      (-3538944000:ℤ))
    else
      (if j.val < 21 then
      (849346560000:ℤ)
    else
      (40768634880000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1087163596800000:ℤ)
    else
      (24352464568320000:ℤ))
    else
      (if j.val < 25 then
      (3397386240000:ℤ)
    else
      (-815372697600000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-39137889484800000:ℤ)
    else
      (-1043677052928000000:ℤ))
    else
      (if j.val < 29 then
      (-23378365985587200000:ℤ)
    else
      (-3261490790400000:ℤ))))))
def rowRow20 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (-69120:ℤ)
    else
      (-2488320:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-89579520:ℤ)
    else
      (-3224862720:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (796262400:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (28665446400:ℤ)
    else
      (1031956070400:ℤ))
    else
      (if j.val < 14 then
      (37150418534400:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-9172942848000:ℤ)
    else
      (if j.val < 17 then
      (-330225942528000:ℤ)
    else
      (-11888133931008000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-427972821516288000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (105672301608960000:ℤ)
    else
      (3804202857922560000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (136951302885212160000:ℤ)
    else
      (4930246903867637760000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (-1217344914535219200000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-43824416923267891200000:ℤ)
    else
      (-1577679009237644083200000:ℤ))
    else
      (if j.val < 29 then
      (-56796444332555186995200000:ℤ)
    else
      (0:ℤ))))))
def rowRow21 (j : Fin 30) : ℤ :=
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
      (6:ℤ)
    else
      (216:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (7776:ℤ)
    else
      (279936:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (-138240:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (-4976640:ℤ)
    else
      (-179159040:ℤ))
    else
      (if j.val < 14 then
      (-6449725440:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2388787200:ℤ)
    else
      (if j.val < 17 then
      (85996339200:ℤ)
    else
      (3095868211200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (111451255603200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (-36691771392000:ℤ)
    else
      (-1320903770112000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-47552535724032000:ℤ)
    else
      (-1711891286065152000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (528361508044800000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (19021014289612800000:ℤ)
    else
      (684756514426060800000:ℤ))
    else
      (if j.val < 29 then
      (24651234519338188800000:ℤ)
    else
      (0:ℤ))))))
def rowRow22 (j : Fin 30) : ℤ :=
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
      (0:ℤ))
    else
      (if j.val < 6 then
      (-138240:ℤ)
    else
      (-4976640:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-179159040:ℤ)
    else
      (-6449725440:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (3185049600:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (114661785600:ℤ)
    else
      (4127824281600:ℤ))
    else
      (if j.val < 14 then
      (148601674137600:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-73383542784000:ℤ)
    else
      (if j.val < 17 then
      (-2641807540224000:ℤ)
    else
      (-95105071448064000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-3423782572130304000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (1690756825743360000:ℤ)
    else
      (60867245726760960000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (2191220846163394560000:ℤ)
    else
      (78883950461882204160000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (-38955037265127014400000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-1402381341544572518400000:ℤ)
    else
      (-50485728295604610662400000:ℤ))
    else
      (if j.val < 29 then
      (-1817486218641765983846400000:ℤ)
    else
      (0:ℤ))))))
def rowRow23 (j : Fin 30) : ℤ :=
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
      (24:ℤ))
    else
      (if j.val < 6 then
      (34560:ℤ)
    else
      (1244160:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (44789760:ℤ)
    else
      (1612431360:ℤ))
    else
      (if j.val < 10 then
      (138240:ℤ)
    else
      (199065600:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (7166361600:ℤ)
    else
      (257989017600:ℤ))
    else
      (if j.val < 14 then
      (9287604633600:ℤ)
    else
      (796262400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (1146617856000:ℤ)
    else
      (if j.val < 17 then
      (41278242816000:ℤ)
    else
      (1486016741376000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (53496602689536000:ℤ)
    else
      (4586471424000:ℤ))
    else
      (if j.val < 21 then
      (6604518850560000:ℤ)
    else
      (237762678620160000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (8559456430325760000:ℤ)
    else
      (308140431491727360000:ℤ))
    else
      (if j.val < 25 then
      (26418075402240000:ℤ)
    else
      (38042028579225600000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1369513028852121600000:ℤ)
    else
      (49302469038676377600000:ℤ))
    else
      (if j.val < 29 then
      (1774888885392349593600000:ℤ)
    else
      (152168114316902400000:ℤ))))))
def rowRow24 (j : Fin 30) : ℤ :=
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
      (6:ℤ)
    else
      (216:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (7776:ℤ)
    else
      (279936:ℤ))
    else
      (if j.val < 10 then
      (24:ℤ)
    else
      (69120:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2488320:ℤ)
    else
      (89579520:ℤ))
    else
      (if j.val < 14 then
      (3224862720:ℤ)
    else
      (276480:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (597196800:ℤ)
    else
      (if j.val < 17 then
      (21499084800:ℤ)
    else
      (773967052800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (27862813900800:ℤ)
    else
      (2388787200:ℤ))
    else
      (if j.val < 21 then
      (4586471424000:ℤ)
    else
      (165112971264000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (5944066965504000:ℤ)
    else
      (213986410758144000:ℤ))
    else
      (if j.val < 25 then
      (18345885696000:ℤ)
    else
      (33022594252800000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1188813393100800000:ℤ)
    else
      (42797282151628800000:ℤ))
    else
      (if j.val < 29 then
      (1540702157458636800000:ℤ)
    else
      (132090377011200000:ℤ))))))
def rowRow25 (j : Fin 30) : ℤ :=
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
      (24:ℤ))
    else
      (if j.val < 6 then
      (69120:ℤ)
    else
      (2488320:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (89579520:ℤ)
    else
      (3224862720:ℤ))
    else
      (if j.val < 10 then
      (276480:ℤ)
    else
      (796262400:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (28665446400:ℤ)
    else
      (1031956070400:ℤ))
    else
      (if j.val < 14 then
      (37150418534400:ℤ)
    else
      (3185049600:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (9172942848000:ℤ)
    else
      (if j.val < 17 then
      (330225942528000:ℤ)
    else
      (11888133931008000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (427972821516288000:ℤ)
    else
      (36691771392000:ℤ))
    else
      (if j.val < 21 then
      (105672301608960000:ℤ)
    else
      (3804202857922560000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (136951302885212160000:ℤ)
    else
      (4930246903867637760000:ℤ))
    else
      (if j.val < 25 then
      (422689206435840000:ℤ)
    else
      (1217344914535219200000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (43824416923267891200000:ℤ)
    else
      (1577679009237644083200000:ℤ))
    else
      (if j.val < 29 then
      (56796444332555186995200000:ℤ)
    else
      (4869379658140876800000:ℤ))))))
def rowRow26 (j : Fin 30) : ℤ :=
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
      (24:ℤ))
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
      (138240:ℤ)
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
      (796262400:ℤ)))))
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
      (4586471424000:ℤ))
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
      (26418075402240000:ℤ)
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
      (152168114316902400000:ℤ))))))
def rowRow27 (j : Fin 30) : ℤ :=
  (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (108:ℤ)
    else
      (6480:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (326592:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (-11520:ℤ)
    else
      (-1244160:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (-74649600:ℤ)
    else
      (-3762339840:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (132710400:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (14332723200:ℤ)
    else
      (859963392000:ℤ))
    else
      (if j.val < 14 then
      (43342154956800:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-1528823808000:ℤ)
    else
      (if j.val < 17 then
      (-165112971264000:ℤ)
    else
      (-9906778275840000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-499301625102336000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (17612050268160000:ℤ)
    else
      (1902101428961280000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (114126085737676800000:ℤ)
    else
      (5751954721178910720000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (-202890819089203200000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-21912208461633945600000:ℤ)
    else
      (-1314732507698036736000000:ℤ))
    else
      (if j.val < 29 then
      (-66262518387981051494400000:ℤ)
    else
      (0:ℤ))))))
def rowRow28 (j : Fin 30) : ℤ :=
  (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (108:ℤ)
    else
      (6480:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (326592:ℤ)
    else
      (4:ℤ))
    else
      (if j.val < 6 then
      (5760:ℤ)
    else
      (622080:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (37324800:ℤ)
    else
      (1881169920:ℤ))
    else
      (if j.val < 10 then
      (23040:ℤ)
    else
      (33177600:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (3583180800:ℤ)
    else
      (214990848000:ℤ))
    else
      (if j.val < 14 then
      (10835538739200:ℤ)
    else
      (132710400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (191102976000:ℤ)
    else
      (if j.val < 17 then
      (20639121408000:ℤ)
    else
      (1238347284480000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (62412703137792000:ℤ)
    else
      (764411904000:ℤ))
    else
      (if j.val < 21 then
      (1100753141760000:ℤ)
    else
      (118881339310080000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (7132880358604800000:ℤ)
    else
      (359497170073681920000:ℤ))
    else
      (if j.val < 25 then
      (4403012567040000:ℤ)
    else
      (6340338096537600000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (684756514426060800000:ℤ)
    else
      (41085390865563648000000:ℤ))
    else
      (if j.val < 29 then
      (2070703699624407859200000:ℤ)
    else
      (25361352386150400000:ℤ))))))
def rowMatrix (i : Fin 29) (j : Fin 30) : ℤ :=
  (if i.val < 14 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (rowRow0 j)
    else
      (if i.val < 2 then
      (rowRow1 j)
    else
      (rowRow2 j)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (rowRow3 j)
    else
      (rowRow4 j))
    else
      (if i.val < 6 then
      (rowRow5 j)
    else
      (rowRow6 j))))
    else
      (if i.val < 10 then
      (if i.val < 8 then
      (rowRow7 j)
    else
      (if i.val < 9 then
      (rowRow8 j)
    else
      (rowRow9 j)))
    else
      (if i.val < 12 then
      (if i.val < 11 then
      (rowRow10 j)
    else
      (rowRow11 j))
    else
      (if i.val < 13 then
      (rowRow12 j)
    else
      (rowRow13 j)))))
    else
      (if i.val < 21 then
      (if i.val < 17 then
      (if i.val < 15 then
      (rowRow14 j)
    else
      (if i.val < 16 then
      (rowRow15 j)
    else
      (rowRow16 j)))
    else
      (if i.val < 19 then
      (if i.val < 18 then
      (rowRow17 j)
    else
      (rowRow18 j))
    else
      (if i.val < 20 then
      (rowRow19 j)
    else
      (rowRow20 j))))
    else
      (if i.val < 25 then
      (if i.val < 23 then
      (if i.val < 22 then
      (rowRow21 j)
    else
      (rowRow22 j))
    else
      (if i.val < 24 then
      (rowRow23 j)
    else
      (rowRow24 j)))
    else
      (if i.val < 27 then
      (if i.val < 26 then
      (rowRow25 j)
    else
      (rowRow26 j))
    else
      (if i.val < 28 then
      (rowRow27 j)
    else
      (rowRow28 j))))))
def needIndex (a : Need) : ℕ :=
  if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=0 ∧ a.t=0 then 0
    else if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=0 ∧ a.t=1 then 1
    else if a.x=1 ∧ a.y=1 ∧ a.r=0 ∧ a.d=1 ∧ a.t=0 then 2
    else if a.x=1 ∧ a.y=1 ∧ a.r=1 ∧ a.d=0 ∧ a.t=0 then 3
    else if a.x=1 ∧ a.y=2 ∧ a.r=0 ∧ a.d=0 ∧ a.t=0 then 4
  else 0

def coverTables : Fin 5 → Fin 21 → List (Fin 29×ℚ) :=
  ![
    ![
      [(23,(-1:ℚ))],
    [(20,(-1:ℚ))],
    [(23,(-1:ℚ))],
    [(14,(-1:ℚ))],
    [(11,(-1:ℚ))],
    [(14,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [(2,(-1:ℚ))],
    [(5,(-1:ℚ))],
    [],
    [],
    [],
    [(5,(1:ℚ))],
    [(2,(1:ℚ))],
    [(5,(1:ℚ))],
    [(14,(1:ℚ))],
    [(11,(1:ℚ))],
    [(14,(1:ℚ))],
    [(23,(1:ℚ))],
    [(20,(1:ℚ))],
    [(23,(1:ℚ))]
    ],
    ![
      [(24,(-1:ℚ))],
    [(21,(-1:ℚ))],
    [(24,(-1:ℚ))],
    [(15,(-1:ℚ))],
    [(12,(-1:ℚ))],
    [(15,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [(3,(-1:ℚ))],
    [(6,(-1:ℚ))],
    [],
    [],
    [],
    [(6,(1:ℚ))],
    [(3,(1:ℚ))],
    [(6,(1:ℚ))],
    [(15,(1:ℚ))],
    [(12,(1:ℚ))],
    [(15,(1:ℚ))],
    [(24,(1:ℚ))],
    [(21,(1:ℚ))],
    [(24,(1:ℚ))]
    ],
    ![
      [(26,(1:ℚ))],
    [],
    [(26,(-1:ℚ))],
    [(17,(1:ℚ))],
    [],
    [(17,(-1:ℚ))],
    [(8,(1:ℚ))],
    [],
    [(8,(-1:ℚ))],
    [],
    [],
    [],
    [(8,(-1:ℚ))],
    [],
    [(8,(1:ℚ))],
    [(17,(-1:ℚ))],
    [],
    [(17,(1:ℚ))],
    [(26,(-1:ℚ))],
    [],
    [(26,(1:ℚ))]
    ],
    ![
      [(28,(1:ℚ))],
    [(27,(1:ℚ))],
    [(28,(1:ℚ))],
    [(19,(1:ℚ))],
    [(18,(1:ℚ))],
    [(19,(1:ℚ))],
    [(10,(1:ℚ))],
    [(9,(1:ℚ))],
    [(10,(1:ℚ))],
    [(1,(1:ℚ))],
    [(0,(1:ℚ))],
    [(1,(1:ℚ))],
    [(10,(1:ℚ))],
    [(9,(1:ℚ))],
    [(10,(1:ℚ))],
    [(19,(1:ℚ))],
    [(18,(1:ℚ))],
    [(19,(1:ℚ))],
    [(28,(1:ℚ))],
    [(27,(1:ℚ))],
    [(28,(1:ℚ))]
    ],
    ![
      [(25,(-1:ℚ))],
    [(22,(-1:ℚ))],
    [(25,(-1:ℚ))],
    [(16,(-1:ℚ))],
    [(13,(-1:ℚ))],
    [(16,(-1:ℚ))],
    [(7,(-1:ℚ))],
    [(4,(-1:ℚ))],
    [(7,(-1:ℚ))],
    [],
    [],
    [],
    [(7,(1:ℚ))],
    [(4,(1:ℚ))],
    [(7,(1:ℚ))],
    [(16,(1:ℚ))],
    [(13,(1:ℚ))],
    [(16,(1:ℚ))],
    [(25,(1:ℚ))],
    [(22,(1:ℚ))],
    [(25,(1:ℚ))]
    ]
  ]
def comb (a : Need) : List (Fin 29×ℚ) :=
  coverTables ⟨(needIndex a)%5,Nat.mod_lt _ (by decide)⟩
    ⟨(a.i*3+a.j)%21,Nat.mod_lt _ (by decide)⟩

private def coverChunk0 : List Need := [
  ⟨0,0,1,1,0,0,0⟩,
  ⟨0,1,1,1,0,0,0⟩,
  ⟨0,2,1,1,0,0,0⟩,
  ⟨1,0,1,1,0,0,0⟩,
  ⟨1,1,1,1,0,0,0⟩,
  ⟨1,2,1,1,0,0,0⟩,
  ⟨2,0,1,1,0,0,0⟩,
  ⟨2,1,1,1,0,0,0⟩,
  ⟨2,2,1,1,0,0,0⟩,
  ⟨3,0,1,1,0,0,0⟩,
  ⟨3,1,1,1,0,0,0⟩,
  ⟨3,2,1,1,0,0,0⟩,
  ⟨4,0,1,1,0,0,0⟩,
  ⟨4,1,1,1,0,0,0⟩,
  ⟨4,2,1,1,0,0,0⟩,
  ⟨5,0,1,1,0,0,0⟩,
  ⟨5,1,1,1,0,0,0⟩,
  ⟨5,2,1,1,0,0,0⟩,
  ⟨6,0,1,1,0,0,0⟩,
  ⟨6,1,1,1,0,0,0⟩,
  ⟨6,2,1,1,0,0,0⟩,
  ⟨0,0,1,1,0,0,1⟩,
  ⟨0,1,1,1,0,0,1⟩,
  ⟨0,2,1,1,0,0,1⟩,
  ⟨1,0,1,1,0,0,1⟩,
  ⟨1,1,1,1,0,0,1⟩,
  ⟨1,2,1,1,0,0,1⟩,
  ⟨2,0,1,1,0,0,1⟩,
  ⟨2,1,1,1,0,0,1⟩,
  ⟨2,2,1,1,0,0,1⟩,
  ⟨3,0,1,1,0,0,1⟩,
  ⟨3,1,1,1,0,0,1⟩,
  ⟨3,2,1,1,0,0,1⟩,
  ⟨4,0,1,1,0,0,1⟩,
  ⟨4,1,1,1,0,0,1⟩,
  ⟨4,2,1,1,0,0,1⟩,
  ⟨5,0,1,1,0,0,1⟩,
  ⟨5,1,1,1,0,0,1⟩,
  ⟨5,2,1,1,0,0,1⟩,
  ⟨6,0,1,1,0,0,1⟩
]
private def coverChunk1 : List Need := [
  ⟨6,1,1,1,0,0,1⟩,
  ⟨6,2,1,1,0,0,1⟩,
  ⟨0,0,1,1,0,1,0⟩,
  ⟨0,1,1,1,0,1,0⟩,
  ⟨0,2,1,1,0,1,0⟩,
  ⟨1,0,1,1,0,1,0⟩,
  ⟨1,1,1,1,0,1,0⟩,
  ⟨1,2,1,1,0,1,0⟩,
  ⟨2,0,1,1,0,1,0⟩,
  ⟨2,1,1,1,0,1,0⟩,
  ⟨2,2,1,1,0,1,0⟩,
  ⟨3,0,1,1,0,1,0⟩,
  ⟨3,1,1,1,0,1,0⟩,
  ⟨3,2,1,1,0,1,0⟩,
  ⟨4,0,1,1,0,1,0⟩,
  ⟨4,1,1,1,0,1,0⟩,
  ⟨4,2,1,1,0,1,0⟩,
  ⟨5,0,1,1,0,1,0⟩,
  ⟨5,1,1,1,0,1,0⟩,
  ⟨5,2,1,1,0,1,0⟩,
  ⟨6,0,1,1,0,1,0⟩,
  ⟨6,1,1,1,0,1,0⟩,
  ⟨6,2,1,1,0,1,0⟩,
  ⟨0,0,1,1,1,0,0⟩,
  ⟨0,1,1,1,1,0,0⟩,
  ⟨0,2,1,1,1,0,0⟩,
  ⟨1,0,1,1,1,0,0⟩,
  ⟨1,1,1,1,1,0,0⟩,
  ⟨1,2,1,1,1,0,0⟩,
  ⟨2,0,1,1,1,0,0⟩,
  ⟨2,1,1,1,1,0,0⟩,
  ⟨2,2,1,1,1,0,0⟩,
  ⟨3,0,1,1,1,0,0⟩,
  ⟨3,1,1,1,1,0,0⟩,
  ⟨3,2,1,1,1,0,0⟩,
  ⟨4,0,1,1,1,0,0⟩,
  ⟨4,1,1,1,1,0,0⟩,
  ⟨4,2,1,1,1,0,0⟩,
  ⟨5,0,1,1,1,0,0⟩,
  ⟨5,1,1,1,1,0,0⟩
]
private def coverChunk2 : List Need := [
  ⟨5,2,1,1,1,0,0⟩,
  ⟨6,0,1,1,1,0,0⟩,
  ⟨6,1,1,1,1,0,0⟩,
  ⟨6,2,1,1,1,0,0⟩,
  ⟨0,0,1,2,0,0,0⟩,
  ⟨0,1,1,2,0,0,0⟩,
  ⟨0,2,1,2,0,0,0⟩,
  ⟨1,0,1,2,0,0,0⟩,
  ⟨1,1,1,2,0,0,0⟩,
  ⟨1,2,1,2,0,0,0⟩,
  ⟨2,0,1,2,0,0,0⟩,
  ⟨2,1,1,2,0,0,0⟩,
  ⟨2,2,1,2,0,0,0⟩,
  ⟨3,0,1,2,0,0,0⟩,
  ⟨3,1,1,2,0,0,0⟩,
  ⟨3,2,1,2,0,0,0⟩,
  ⟨4,0,1,2,0,0,0⟩,
  ⟨4,1,1,2,0,0,0⟩,
  ⟨4,2,1,2,0,0,0⟩,
  ⟨5,0,1,2,0,0,0⟩,
  ⟨5,1,1,2,0,0,0⟩,
  ⟨5,2,1,2,0,0,0⟩,
  ⟨6,0,1,2,0,0,0⟩,
  ⟨6,1,1,2,0,0,0⟩,
  ⟨6,2,1,2,0,0,0⟩
]
private theorem coverPart0 : coverChunk0.all (fun a : Need => decide (∀ j : Fin 30,(intEntry 7 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart1 : coverChunk1.all (fun a : Need => decide (∀ j : Fin 30,(intEntry 7 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
private theorem coverPart2 : coverChunk2.all (fun a : Need => decide (∀ j : Fin 30,(intEntry 7 3 a (cols j):ℚ)=combine (comb a) (fun i => (rowMatrix i j:ℚ)))) = true := by decide +kernel
theorem exactCover_ok : homogeneousCoverCheck 7 3 2 1 cols rowMatrix comb=true := by
  unfold homogeneousCoverCheck
  rw [show needs 7 3 5 2 1 = coverChunk0 ++ (coverChunk1 ++ (coverChunk2)) from by decide +kernel]
  simp only [List.all_append, coverPart0, coverPart1, coverPart2]; rfl


def pivot : Fin 29 ⊕ Fin 1 ≃ Fin 30 := finSumFinEquiv

def invRows : List (List ℕ) := [
  [128,168,572,825,205,503,98,303,918,268,486,716,220,927,209,985,13,660,638,559,662,874,191,917,509,965,158,228,760],
  [851,633,419,844,685,360,311,670,513,505,298,704,277,286,901,403,738,143,789,447,758,285,168,808,852,110,596,386,513],
  [853,613,49,673,823,290,510,73,813,1007,898,355,518,637,716,568,662,982,197,972,641,608,179,112,689,594,610,561,27],
  [700,198,704,510,909,252,690,17,143,575,408,980,383,970,881,777,413,787,985,272,395,439,238,917,246,301,364,642,662],
  [755,616,709,303,508,593,475,717,558,950,527,287,436,158,592,668,889,57,834,897,334,648,756,403,251,213,465,174,505],
  [327,667,245,306,396,793,1000,199,634,565,19,687,918,547,419,462,800,898,744,74,130,406,491,730,450,401,623,45,203],
  [61,474,3,193,643,591,964,173,852,80,236,313,3,666,379,971,195,538,508,735,987,42,665,483,889,625,768,767,808],
  [438,525,248,891,852,106,789,836,523,535,46,14,918,590,714,815,807,897,220,264,98,522,723,16,835,90,431,521,494],
  [884,292,464,757,861,973,87,157,146,56,89,816,83,31,971,256,227,733,934,334,912,9,123,975,672,356,372,415,989],
  [99,388,793,304,629,534,229,344,546,386,729,891,999,682,253,370,570,542,491,439,125,593,586,519,260,308,357,105,185],
  [223,521,717,345,91,964,672,720,290,383,137,615,813,544,689,788,929,943,595,186,86,120,70,428,216,962,416,477,362],
  [268,563,44,738,498,542,448,400,599,705,300,786,900,266,807,847,397,66,122,583,750,624,76,247,202,433,327,153,494],
  [678,190,685,143,442,936,359,79,66,407,728,591,478,545,413,687,222,431,341,153,993,110,135,952,200,18,864,120,670],
  [268,504,117,216,498,453,994,72,634,858,806,377,359,109,689,572,839,73,915,442,438,793,100,99,375,486,351,268,54],
  [185,579,339,948,825,52,779,977,353,423,440,389,10,493,612,847,578,654,773,259,823,831,490,833,67,262,378,565,933],
  [360,806,558,16,911,335,70,934,638,947,990,762,896,597,215,267,162,557,7,331,18,931,703,713,118,45,557,904,595],
  [955,720,577,274,685,76,846,604,987,928,550,752,301,17,574,605,149,209,2,412,681,149,33,625,55,387,841,123,318],
  [662,958,54,775,270,46,355,549,540,557,700,932,177,108,219,498,563,442,310,205,119,822,711,55,165,821,75,53,400],
  [661,765,450,519,948,592,234,336,748,299,264,584,943,844,928,439,397,96,857,340,706,841,281,98,857,118,137,581,594],
  [605,741,478,545,842,898,848,48,632,13,835,820,253,415,434,980,450,81,365,138,601,11,587,407,118,884,605,626,74],
  [734,60,641,448,615,359,239,832,953,472,827,990,638,815,774,87,982,820,310,906,466,460,817,351,171,580,343,406,187],
  [297,851,630,411,691,894,819,839,791,304,602,773,584,21,597,1006,760,449,683,115,737,284,680,666,919,13,685,965,174],
  [953,826,238,269,38,212,351,279,706,6,425,10,341,644,272,149,54,35,570,951,323,136,607,302,384,736,572,761,444],
  [139,308,516,42,519,988,548,664,355,605,797,183,159,116,630,161,590,211,543,535,802,830,566,494,714,424,200,83,76],
  [419,38,448,952,570,726,224,260,155,373,608,962,414,23,824,471,308,425,862,199,173,992,956,321,34,889,486,612,649],
  [240,1002,256,194,621,277,404,929,439,765,502,964,604,430,946,565,20,363,580,668,3,197,928,231,134,123,911,358,803],
  [104,767,174,125,80,308,543,11,897,468,580,549,316,441,397,118,413,250,337,493,264,1007,807,588,957,142,700,236,61],
  [125,288,751,324,918,771,214,134,566,150,21,293,721,784,36,640,392,988,1006,118,666,707,912,750,527,300,541,25,592],
  [482,936,562,919,362,854,20,76,96,54,241,400,587,351,919,435,353,704,457,348,887,894,66,738,66,365,960,232,357]
]
def bCols : List (List ℕ) := [
  [1,1,2,0,2,2,0,2,0,1,1,4,0,4,4,0,4,0,1,1,6,0,6,6,0,6,0,1,1],
  [0,0,8,0,8,8,0,8,0,12,12,64,0,64,64,0,64,0,48,48,216,0,216,216,0,216,0,108,108],
  [0,0,32,0,32,32,0,32,0,80,80,15,0,15,15,0,15,0,271,271,713,0,713,713,0,713,0,426,426],
  [0,0,128,0,128,128,0,128,0,448,448,240,0,240,240,0,240,0,420,420,443,0,443,443,0,443,0,685,685],
  [0,4,0,0,0,8,0,8,8,0,4,0,0,0,16,0,16,16,0,4,0,0,0,24,0,24,24,0,4],
  [576,721,482,2,964,768,2,527,0,241,384,617,4,225,196,4,392,0,911,49,501,6,1002,254,6,508,0,588,715],
  [0,0,919,8,829,45,8,90,0,874,572,791,64,573,109,64,218,0,341,334,883,216,757,63,216,126,0,946,536],
  [0,0,649,32,289,180,32,360,0,109,450,548,15,87,735,15,461,0,685,162,509,713,9,250,713,500,0,256,881],
  [0,0,578,128,147,720,128,431,0,5,502,696,240,383,661,240,313,0,209,400,162,443,324,928,443,847,0,189,410],
  [0,866,0,0,0,45,8,90,45,0,527,0,0,0,784,16,559,784,0,196,0,0,0,7,24,14,7,0,842],
  [824,206,127,964,508,284,527,127,0,568,142,74,225,296,523,392,74,0,523,383,969,1002,849,999,508,969,0,666,671],
  [0,0,508,829,14,127,90,508,0,762,695,175,573,700,296,218,175,0,888,222,578,757,294,649,126,578,0,289,829],
  [0,0,14,289,56,508,360,14,0,35,261,782,87,101,700,461,782,0,473,875,628,9,494,157,500,628,0,187,299],
  [0,0,56,147,224,14,431,56,0,196,49,404,383,607,101,313,404,0,707,429,410,324,631,607,847,410,0,142,540],
  [0,824,0,0,0,127,90,508,127,0,568,0,0,0,74,559,296,74,0,523,0,0,0,969,14,849,969,0,666],
  [394,203,337,381,678,84,852,672,0,673,42,820,222,506,402,560,189,0,205,605,696,889,523,922,979,313,0,116,490],
  [0,0,339,515,694,336,381,670,0,4,504,3,525,24,378,888,1006,0,759,788,840,725,666,904,938,169,0,420,452],
  [0,0,347,42,758,335,515,662,0,363,333,48,328,384,1003,82,961,0,60,497,979,875,769,256,471,30,0,984,886],
  [0,0,379,168,5,331,42,630,0,822,654,768,203,90,913,303,241,0,335,841,938,221,441,135,812,71,0,758,662],
  [0,812,0,0,0,336,381,670,336,0,168,0,0,0,599,222,756,599,0,402,0,0,0,661,889,243,661,0,951],
  [928,58,497,339,889,977,336,497,0,753,993,360,253,715,527,599,360,0,90,384,603,766,567,353,661,603,0,605,227],
  [0,0,979,347,529,881,335,979,0,964,817,715,12,341,360,503,715,0,284,270,519,333,232,600,589,519,0,764,300],
  [0,0,889,379,98,497,331,889,0,709,738,341,192,411,715,985,341,0,174,137,522,889,280,411,15,522,0,435,847],
  [0,0,529,507,392,979,315,529,0,338,904,411,45,522,341,625,411,0,467,849,630,725,999,670,540,630,0,735,109],
  [0,232,0,0,0,881,335,979,881,0,945,0,0,0,90,378,431,90,0,527,0,0,0,403,626,394,403,0,908],
  [767,449,715,467,682,829,849,294,0,862,919,35,791,111,598,617,974,0,261,654,405,997,852,145,756,604,0,572,865],
  [0,0,842,859,710,289,369,167,0,254,938,560,548,767,487,791,449,0,420,113,454,577,402,175,982,555,0,227,592],
  [0,0,341,409,822,147,467,668,0,348,872,888,696,164,729,548,121,0,101,659,200,592,346,246,37,809,0,503,205],
  [0,0,355,627,261,588,859,654,0,738,40,82,37,606,565,696,927,0,648,232,137,123,348,784,323,872,0,328,242]
]
def inverse : Matrix (Fin 29) (Fin 29) (ZMod 1009) :=
  matrixOfRows invRows
private theorem invRows_ok : rowsOK 1009 29 29 invRows = true := by decide +kernel
private theorem bCols_ok : rowsOK 1009 29 29 bCols = true := by decide +kernel
private theorem invRowCheck0 : checkCols 1009 0 (invRows.getD 0 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck1 : checkCols 1009 1 (invRows.getD 1 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck2 : checkCols 1009 2 (invRows.getD 2 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck3 : checkCols 1009 3 (invRows.getD 3 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck4 : checkCols 1009 4 (invRows.getD 4 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck5 : checkCols 1009 5 (invRows.getD 5 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck6 : checkCols 1009 6 (invRows.getD 6 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck7 : checkCols 1009 7 (invRows.getD 7 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck8 : checkCols 1009 8 (invRows.getD 8 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck9 : checkCols 1009 9 (invRows.getD 9 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck10 : checkCols 1009 10 (invRows.getD 10 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck11 : checkCols 1009 11 (invRows.getD 11 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck12 : checkCols 1009 12 (invRows.getD 12 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck13 : checkCols 1009 13 (invRows.getD 13 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck14 : checkCols 1009 14 (invRows.getD 14 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck15 : checkCols 1009 15 (invRows.getD 15 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck16 : checkCols 1009 16 (invRows.getD 16 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck17 : checkCols 1009 17 (invRows.getD 17 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck18 : checkCols 1009 18 (invRows.getD 18 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck19 : checkCols 1009 19 (invRows.getD 19 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck20 : checkCols 1009 20 (invRows.getD 20 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck21 : checkCols 1009 21 (invRows.getD 21 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck22 : checkCols 1009 22 (invRows.getD 22 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck23 : checkCols 1009 23 (invRows.getD 23 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck24 : checkCols 1009 24 (invRows.getD 24 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck25 : checkCols 1009 25 (invRows.getD 25 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck26 : checkCols 1009 26 (invRows.getD 26 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck27 : checkCols 1009 27 (invRows.getD 27 []) 0 bCols = true := by decide +kernel
private theorem invRowCheck28 : checkCols 1009 28 (invRows.getD 28 []) 0 bCols = true := by decide +kernel
private theorem bCol0_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨0, by decide⟩ = bCols.getD 0 [] := by decide +kernel
private theorem bCol1_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨1, by decide⟩ = bCols.getD 1 [] := by decide +kernel
private theorem bCol2_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨2, by decide⟩ = bCols.getD 2 [] := by decide +kernel
private theorem bCol3_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨3, by decide⟩ = bCols.getD 3 [] := by decide +kernel
private theorem bCol4_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨4, by decide⟩ = bCols.getD 4 [] := by decide +kernel
private theorem bCol5_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨5, by decide⟩ = bCols.getD 5 [] := by decide +kernel
private theorem bCol6_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨6, by decide⟩ = bCols.getD 6 [] := by decide +kernel
private theorem bCol7_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨7, by decide⟩ = bCols.getD 7 [] := by decide +kernel
private theorem bCol8_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨8, by decide⟩ = bCols.getD 8 [] := by decide +kernel
private theorem bCol9_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨9, by decide⟩ = bCols.getD 9 [] := by decide +kernel
private theorem bCol10_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨10, by decide⟩ = bCols.getD 10 [] := by decide +kernel
private theorem bCol11_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨11, by decide⟩ = bCols.getD 11 [] := by decide +kernel
private theorem bCol12_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨12, by decide⟩ = bCols.getD 12 [] := by decide +kernel
private theorem bCol13_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨13, by decide⟩ = bCols.getD 13 [] := by decide +kernel
private theorem bCol14_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨14, by decide⟩ = bCols.getD 14 [] := by decide +kernel
private theorem bCol15_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨15, by decide⟩ = bCols.getD 15 [] := by decide +kernel
private theorem bCol16_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨16, by decide⟩ = bCols.getD 16 [] := by decide +kernel
private theorem bCol17_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨17, by decide⟩ = bCols.getD 17 [] := by decide +kernel
private theorem bCol18_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨18, by decide⟩ = bCols.getD 18 [] := by decide +kernel
private theorem bCol19_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨19, by decide⟩ = bCols.getD 19 [] := by decide +kernel
private theorem bCol20_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨20, by decide⟩ = bCols.getD 20 [] := by decide +kernel
private theorem bCol21_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨21, by decide⟩ = bCols.getD 21 [] := by decide +kernel
private theorem bCol22_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨22, by decide⟩ = bCols.getD 22 [] := by decide +kernel
private theorem bCol23_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨23, by decide⟩ = bCols.getD 23 [] := by decide +kernel
private theorem bCol24_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨24, by decide⟩ = bCols.getD 24 [] := by decide +kernel
private theorem bCol25_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨25, by decide⟩ = bCols.getD 25 [] := by decide +kernel
private theorem bCol26_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨26, by decide⟩ = bCols.getD 26 [] := by decide +kernel
private theorem bCol27_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨27, by decide⟩ = bCols.getD 27 [] := by decide +kernel
private theorem bCol28_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨28, by decide⟩ = bCols.getD 28 [] := by decide +kernel
theorem inverse_ok : inverse * reduceMat 1009 (pivotBlock rowMatrix pivot) = 1 := by
  change matrixOfRows (p := 1009) (R := 29) invRows * reduceMat 1009 (pivotBlock rowMatrix pivot) = 1
  have hbOK := rowsOK_spec (p := 1009) (rowsLen := 29) (colsLen := 29) bCols_ok
  have hb : reduceMat 1009 (pivotBlock rowMatrix pivot) = matrixOfCols (p := 1009) (R := 29) bCols := by
    apply eq_matrixOfCols (p := 1009) (R := 29) _ bCols hbOK.1 hbOK.2.1 hbOK.2.2
    intro j
    fin_cases j
    · exact bCol0_ok
    · exact bCol1_ok
    · exact bCol2_ok
    · exact bCol3_ok
    · exact bCol4_ok
    · exact bCol5_ok
    · exact bCol6_ok
    · exact bCol7_ok
    · exact bCol8_ok
    · exact bCol9_ok
    · exact bCol10_ok
    · exact bCol11_ok
    · exact bCol12_ok
    · exact bCol13_ok
    · exact bCol14_ok
    · exact bCol15_ok
    · exact bCol16_ok
    · exact bCol17_ok
    · exact bCol18_ok
    · exact bCol19_ok
    · exact bCol20_ok
    · exact bCol21_ok
    · exact bCol22_ok
    · exact bCol23_ok
    · exact bCol24_ok
    · exact bCol25_ok
    · exact bCol26_ok
    · exact bCol27_ok
    · exact bCol28_ok
  rw [hb]
  have hinOK := rowsOK_spec (p := 1009) (rowsLen := 29) (colsLen := 29) invRows_ok
  have hchk : ∀ i : Fin 29, checkCols 1009 i.val (invRows.getD i.val []) 0 bCols = true := by
    intro i
    fin_cases i
    · exact invRowCheck0
    · exact invRowCheck1
    · exact invRowCheck2
    · exact invRowCheck3
    · exact invRowCheck4
    · exact invRowCheck5
    · exact invRowCheck6
    · exact invRowCheck7
    · exact invRowCheck8
    · exact invRowCheck9
    · exact invRowCheck10
    · exact invRowCheck11
    · exact invRowCheck12
    · exact invRowCheck13
    · exact invRowCheck14
    · exact invRowCheck15
    · exact invRowCheck16
    · exact invRowCheck17
    · exact invRowCheck18
    · exact invRowCheck19
    · exact invRowCheck20
    · exact invRowCheck21
    · exact invRowCheck22
    · exact invRowCheck23
    · exact invRowCheck24
    · exact invRowCheck25
    · exact invRowCheck26
    · exact invRowCheck27
    · exact invRowCheck28
  exact inverse_of_checks (p := 1009) (R := 29) (by decide) invRows bCols
    hinOK.1 hinOK.2.1 hinOK.2.2 hbOK.1 hbOK.2.1 hbOK.2.2 hchk


def uRowsMod : List (List ℕ) := [
  [1,0,0,0,0,576,0,0,0,0,824,0,0,0,0,394,0,0,0,0,928,0,0,0,0,767,0,0,0,0],
  [1,0,0,0,4,721,0,0,0,866,206,0,0,0,824,203,0,0,0,812,58,0,0,0,232,449,0,0,0,787],
  [2,8,32,128,0,482,919,649,578,0,127,508,14,56,0,337,339,347,379,0,497,979,889,529,0,715,842,341,355,0],
  [0,0,0,0,0,2,8,32,128,0,964,829,289,147,0,381,515,42,168,0,339,347,379,507,0,467,859,409,627,0],
  [2,8,32,128,0,964,829,289,147,0,508,14,56,224,0,678,694,758,5,0,889,529,98,392,0,682,710,822,261,0],
  [2,8,32,128,8,768,45,180,720,45,284,127,508,14,127,84,336,335,331,336,977,881,497,979,881,829,289,147,588,289],
  [0,0,0,0,0,2,8,32,128,8,527,90,360,431,90,852,381,515,42,381,336,335,331,315,335,849,369,467,859,369],
  [2,8,32,128,8,527,90,360,431,90,127,508,14,56,508,672,670,662,630,670,497,979,889,529,979,294,167,668,654,167],
  [0,0,0,0,8,0,0,0,0,45,0,0,0,0,127,0,0,0,0,336,0,0,0,0,881,0,0,0,0,289],
  [1,12,80,448,0,241,874,109,5,0,568,762,35,196,0,673,4,363,822,0,753,964,709,338,0,862,254,348,738,0],
  [1,12,80,448,4,384,572,450,502,527,142,695,261,49,568,42,504,333,654,168,993,817,738,904,945,919,938,872,40,649],
  [4,64,15,240,0,617,791,548,696,0,74,175,782,404,0,820,3,48,768,0,360,715,341,411,0,35,560,888,82,0],
  [0,0,0,0,0,4,64,15,240,0,225,573,87,383,0,222,525,328,203,0,253,12,192,45,0,791,548,696,37,0],
  [4,64,15,240,0,225,573,87,383,0,296,700,101,607,0,506,24,384,90,0,715,341,411,522,0,111,767,164,606,0],
  [4,64,15,240,16,196,109,735,661,784,523,296,700,101,74,402,378,1003,913,599,527,360,715,341,90,598,487,729,565,374],
  [0,0,0,0,0,4,64,15,240,16,392,218,461,313,559,560,888,82,303,222,599,503,985,625,378,617,791,548,696,450],
  [4,64,15,240,16,392,218,461,313,559,74,175,782,404,296,189,1006,961,241,756,360,715,341,411,431,974,449,121,927,869],
  [0,0,0,0,16,0,0,0,0,784,0,0,0,0,74,0,0,0,0,599,0,0,0,0,90,0,0,0,0,374],
  [1,48,271,420,0,911,341,685,209,0,523,888,473,707,0,205,759,60,335,0,90,284,174,467,0,261,420,101,648,0],
  [1,48,271,420,4,49,334,162,400,196,383,222,875,429,523,605,788,497,841,402,384,270,137,849,527,654,113,659,232,598],
  [6,216,713,443,0,501,883,509,162,0,969,578,628,410,0,696,840,979,938,0,603,519,522,630,0,405,454,200,137,0],
  [0,0,0,0,0,6,216,713,443,0,1002,757,9,324,0,889,725,875,221,0,766,333,889,725,0,997,577,592,123,0],
  [6,216,713,443,0,1002,757,9,324,0,849,294,494,631,0,523,666,769,441,0,567,232,280,999,0,852,402,346,348,0],
  [6,216,713,443,24,254,63,250,928,7,999,649,157,607,969,922,904,256,135,661,353,600,411,670,403,145,175,246,784,580],
  [0,0,0,0,0,6,216,713,443,24,508,126,500,847,14,979,938,471,812,889,661,589,15,540,626,756,982,37,323,1006],
  [6,216,713,443,24,508,126,500,847,14,969,578,628,410,849,313,169,30,71,243,603,519,522,630,394,604,555,809,872,398],
  [0,0,0,0,24,0,0,0,0,7,0,0,0,0,969,0,0,0,0,661,0,0,0,0,403,0,0,0,0,580],
  [1,108,426,685,0,588,946,256,189,0,666,289,187,142,0,116,420,984,758,0,605,764,435,735,0,572,227,503,328,0],
  [1,108,426,685,4,715,536,881,410,842,671,829,299,540,666,490,452,886,662,951,227,300,847,109,908,865,592,205,242,433]
]
private theorem uRowsOK : rowsOK 1009 29 30 uRowsMod = true := by decide +kernel
private theorem uRow0_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨0, by decide⟩ = uRowsMod.getD 0 [] := by decide +kernel
private theorem uRow1_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨1, by decide⟩ = uRowsMod.getD 1 [] := by decide +kernel
private theorem uRow2_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨2, by decide⟩ = uRowsMod.getD 2 [] := by decide +kernel
private theorem uRow3_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨3, by decide⟩ = uRowsMod.getD 3 [] := by decide +kernel
private theorem uRow4_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨4, by decide⟩ = uRowsMod.getD 4 [] := by decide +kernel
private theorem uRow5_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨5, by decide⟩ = uRowsMod.getD 5 [] := by decide +kernel
private theorem uRow6_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨6, by decide⟩ = uRowsMod.getD 6 [] := by decide +kernel
private theorem uRow7_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨7, by decide⟩ = uRowsMod.getD 7 [] := by decide +kernel
private theorem uRow8_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨8, by decide⟩ = uRowsMod.getD 8 [] := by decide +kernel
private theorem uRow9_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨9, by decide⟩ = uRowsMod.getD 9 [] := by decide +kernel
private theorem uRow10_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨10, by decide⟩ = uRowsMod.getD 10 [] := by decide +kernel
private theorem uRow11_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨11, by decide⟩ = uRowsMod.getD 11 [] := by decide +kernel
private theorem uRow12_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨12, by decide⟩ = uRowsMod.getD 12 [] := by decide +kernel
private theorem uRow13_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨13, by decide⟩ = uRowsMod.getD 13 [] := by decide +kernel
private theorem uRow14_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨14, by decide⟩ = uRowsMod.getD 14 [] := by decide +kernel
private theorem uRow15_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨15, by decide⟩ = uRowsMod.getD 15 [] := by decide +kernel
private theorem uRow16_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨16, by decide⟩ = uRowsMod.getD 16 [] := by decide +kernel
private theorem uRow17_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨17, by decide⟩ = uRowsMod.getD 17 [] := by decide +kernel
private theorem uRow18_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨18, by decide⟩ = uRowsMod.getD 18 [] := by decide +kernel
private theorem uRow19_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨19, by decide⟩ = uRowsMod.getD 19 [] := by decide +kernel
private theorem uRow20_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨20, by decide⟩ = uRowsMod.getD 20 [] := by decide +kernel
private theorem uRow21_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨21, by decide⟩ = uRowsMod.getD 21 [] := by decide +kernel
private theorem uRow22_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨22, by decide⟩ = uRowsMod.getD 22 [] := by decide +kernel
private theorem uRow23_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨23, by decide⟩ = uRowsMod.getD 23 [] := by decide +kernel
private theorem uRow24_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨24, by decide⟩ = uRowsMod.getD 24 [] := by decide +kernel
private theorem uRow25_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨25, by decide⟩ = uRowsMod.getD 25 [] := by decide +kernel
private theorem uRow26_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨26, by decide⟩ = uRowsMod.getD 26 [] := by decide +kernel
private theorem uRow27_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨27, by decide⟩ = uRowsMod.getD 27 [] := by decide +kernel
private theorem uRow28_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨28, by decide⟩ = uRowsMod.getD 28 [] := by decide +kernel
theorem rowMatrix_eq : reduceMat 1009 rowMatrix = matrixOfRowsRect (p := 1009) (R := 29) (N := 30) uRowsMod := by
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 29) (colsLen := 30) uRowsOK
  apply eq_matrixOfRowsRect (p := 1009) (R := 29) (N := 30) _ uRowsMod hOK.1 hOK.2.1 hOK.2.2
  intro i
  fin_cases i
  · exact uRow0_ok
  · exact uRow1_ok
  · exact uRow2_ok
  · exact uRow3_ok
  · exact uRow4_ok
  · exact uRow5_ok
  · exact uRow6_ok
  · exact uRow7_ok
  · exact uRow8_ok
  · exact uRow9_ok
  · exact uRow10_ok
  · exact uRow11_ok
  · exact uRow12_ok
  · exact uRow13_ok
  · exact uRow14_ok
  · exact uRow15_ok
  · exact uRow16_ok
  · exact uRow17_ok
  · exact uRow18_ok
  · exact uRow19_ok
  · exact uRow20_ok
  · exact uRow21_ok
  · exact uRow22_ok
  · exact uRow23_ok
  · exact uRow24_ok
  · exact uRow25_ok
  · exact uRow26_ok
  · exact uRow27_ok
  · exact uRow28_ok
def kernel0 : Fin 30→ZMod 1009 := fun i =>
  (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (256:ZMod 1009)
    else
      (if i.val < 2 then
      (638:ZMod 1009)
    else
      (968:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (711:ZMod 1009)
    else
      (826:ZMod 1009))
    else
      (if i.val < 6 then
      (408:ZMod 1009)
    else
      (771:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (790:ZMod 1009)
    else
      (322:ZMod 1009))
    else
      (if i.val < 10 then
      (7:ZMod 1009)
    else
      (400:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (139:ZMod 1009)
    else
      (167:ZMod 1009))
    else
      (if i.val < 14 then
      (162:ZMod 1009)
    else
      (834:ZMod 1009)))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (999:ZMod 1009)
    else
      (if i.val < 17 then
      (623:ZMod 1009)
    else
      (778:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (762:ZMod 1009)
    else
      (535:ZMod 1009))
    else
      (if i.val < 21 then
      (584:ZMod 1009)
    else
      (288:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (411:ZMod 1009)
    else
      (748:ZMod 1009))
    else
      (if i.val < 25 then
      (822:ZMod 1009)
    else
      (513:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (108:ZMod 1009)
    else
      (18:ZMod 1009))
    else
      (if i.val < 29 then
      (35:ZMod 1009)
    else
      (1:ZMod 1009))))))
def kerVals0 : List ℕ := [256,638,968,711,826,408,771,790,322,7,400,139,167,162,834,999,623,778,762,535,584,288,411,748,822,513,108,18,35,1]
private theorem kerVals0_eq : List.ofFn (fun k : Fin 30 => (kernel0 k).val) = kerVals0 := by decide +kernel
private theorem k0row0 : dotZ (uRowsMod.getD 0 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row1 : dotZ (uRowsMod.getD 1 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row2 : dotZ (uRowsMod.getD 2 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row3 : dotZ (uRowsMod.getD 3 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row4 : dotZ (uRowsMod.getD 4 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row5 : dotZ (uRowsMod.getD 5 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row6 : dotZ (uRowsMod.getD 6 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row7 : dotZ (uRowsMod.getD 7 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row8 : dotZ (uRowsMod.getD 8 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row9 : dotZ (uRowsMod.getD 9 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row10 : dotZ (uRowsMod.getD 10 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row11 : dotZ (uRowsMod.getD 11 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row12 : dotZ (uRowsMod.getD 12 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row13 : dotZ (uRowsMod.getD 13 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row14 : dotZ (uRowsMod.getD 14 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row15 : dotZ (uRowsMod.getD 15 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row16 : dotZ (uRowsMod.getD 16 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row17 : dotZ (uRowsMod.getD 17 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row18 : dotZ (uRowsMod.getD 18 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row19 : dotZ (uRowsMod.getD 19 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row20 : dotZ (uRowsMod.getD 20 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row21 : dotZ (uRowsMod.getD 21 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row22 : dotZ (uRowsMod.getD 22 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row23 : dotZ (uRowsMod.getD 23 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row24 : dotZ (uRowsMod.getD 24 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row25 : dotZ (uRowsMod.getD 25 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row26 : dotZ (uRowsMod.getD 26 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row27 : dotZ (uRowsMod.getD 27 []) kerVals0 % 1009 = 0 := by decide +kernel
private theorem k0row28 : dotZ (uRowsMod.getD 28 []) kerVals0 % 1009 = 0 := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0=0 := by
  rw [rowMatrix_eq]
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 29) (colsLen := 30) uRowsOK
  apply mulVec_zero_of_rowChecks (p := 1009) (R := 29) (N := 30) _ kernel0 uRowsMod kerVals0 hOK.1 hOK.2.1 hOK.2.2 rfl kerVals0_eq
  intro i
  fin_cases i
  · exact k0row0
  · exact k0row1
  · exact k0row2
  · exact k0row3
  · exact k0row4
  · exact k0row5
  · exact k0row6
  · exact k0row7
  · exact k0row8
  · exact k0row9
  · exact k0row10
  · exact k0row11
  · exact k0row12
  · exact k0row13
  · exact k0row14
  · exact k0row15
  · exact k0row16
  · exact k0row17
  · exact k0row18
  · exact k0row19
  · exact k0row20
  · exact k0row21
  · exact k0row22
  · exact k0row23
  · exact k0row24
  · exact k0row25
  · exact k0row26
  · exact k0row27
  · exact k0row28


def system : MonomialSystem 7 3 3 1009 where
  n := 5
  N := 30
  R := 29
  free := 1
  A := 2
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := det_nonzero_of_mod_inverse 1009 (pivotBlock rowMatrix pivot) inverse inverse_ok
  W := 7
  hw := by decide
  budget := by decide
  lo := -10
  hi := 2
  exponent_bounds := by decide +kernel

def topColumns : Finset (Fin 30) :=
  topIndices Finset.univ 7 3 3 (fun i=>(cols i).u) (fun i=>(cols i).v) (fun i=>(cols i).s) 7
theorem top_ok : topColumns=({3,4,8,9,13,14,18,19,23,24,28,29}:Finset (Fin 30)) := by decide +kernel

def termVec0 (a b : ZMod 1009) : Fin 30 → ZMod 1009 := fun i =>
  (if i.val < 15 then
      (if i.val < 7 then
      (if i.val < 3 then
      (if i.val < 1 then
      (0:ZMod 1009)
    else
      (if i.val < 2 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 5 then
      (if i.val < 4 then
      (711:ZMod 1009)*a^10*b^2
    else
      (826:ZMod 1009)*a^12*b^0)
    else
      (if i.val < 6 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 11 then
      (if i.val < 9 then
      (if i.val < 8 then
      (0:ZMod 1009)
    else
      (966:ZMod 1009)*a^8*b^4)
    else
      (if i.val < 10 then
      (21:ZMod 1009)*a^10*b^2
    else
      (0:ZMod 1009)))
    else
      (if i.val < 13 then
      (if i.val < 12 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 14 then
      (449:ZMod 1009)*a^6*b^6
    else
      (443:ZMod 1009)*a^8*b^4))))
    else
      (if i.val < 22 then
      (if i.val < 18 then
      (if i.val < 16 then
      (0:ZMod 1009)
    else
      (if i.val < 17 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009)))
    else
      (if i.val < 20 then
      (if i.val < 19 then
      (394:ZMod 1009)*a^4*b^8
    else
      (319:ZMod 1009)*a^6*b^6)
    else
      (if i.val < 21 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))))
    else
      (if i.val < 26 then
      (if i.val < 24 then
      (if i.val < 23 then
      (0:ZMod 1009)
    else
      (48:ZMod 1009)*a^2*b^10)
    else
      (if i.val < 25 then
      (997:ZMod 1009)*a^4*b^8
    else
      (0:ZMod 1009)))
    else
      (if i.val < 28 then
      (if i.val < 27 then
      (0:ZMod 1009)
    else
      (0:ZMod 1009))
    else
      (if i.val < 29 then
      (433:ZMod 1009)*a^0*b^12
    else
      (243:ZMod 1009)*a^2*b^10)))))
def poly0 (a b : ZMod 1009) : ZMod 1009 :=
  711*a^10*b^2+826*a^12*b^0+966*a^8*b^4+21*a^10*b^2+449*a^6*b^6+443*a^8*b^4+394*a^4*b^8+319*a^6*b^6+48*a^2*b^10+997*a^4*b^8+433*a^0*b^12+243*a^2*b^10
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b=poly0 a b := by
  change homogeneousTopLinear topColumns 3 3
    (fun i=>(cols i).v) (fun i=>(cols i).s) kernel0 (-10) 2 a b=poly0 a b
  unfold homogeneousTopLinear
  rw [top_ok]
  trans (∑ i ∈ ({3,4,8,9,13,14,18,19,23,24,28,29}:Finset (Fin 30)), termVec0 a b i)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (711:ZMod 1009)*3^0*a^10*b^2=(711:ZMod 1009)*a^10*b^2
      rw [show (711:ZMod 1009)*3^0=711 by decide]
    · change (826:ZMod 1009)*3^0*a^12*b^0=(826:ZMod 1009)*a^12*b^0
      rw [show (826:ZMod 1009)*3^0=826 by decide]
    · change (322:ZMod 1009)*3^1*a^8*b^4=(966:ZMod 1009)*a^8*b^4
      rw [show (322:ZMod 1009)*3^1=966 by decide]
    · change (7:ZMod 1009)*3^1*a^10*b^2=(21:ZMod 1009)*a^10*b^2
      rw [show (7:ZMod 1009)*3^1=21 by decide]
    · change (162:ZMod 1009)*3^2*a^6*b^6=(449:ZMod 1009)*a^6*b^6
      rw [show (162:ZMod 1009)*3^2=449 by decide]
    · change (834:ZMod 1009)*3^2*a^8*b^4=(443:ZMod 1009)*a^8*b^4
      rw [show (834:ZMod 1009)*3^2=443 by decide]
    · change (762:ZMod 1009)*3^3*a^4*b^8=(394:ZMod 1009)*a^4*b^8
      rw [show (762:ZMod 1009)*3^3=394 by decide]
    · change (535:ZMod 1009)*3^3*a^6*b^6=(319:ZMod 1009)*a^6*b^6
      rw [show (535:ZMod 1009)*3^3=319 by decide]
    · change (748:ZMod 1009)*3^4*a^2*b^10=(48:ZMod 1009)*a^2*b^10
      rw [show (748:ZMod 1009)*3^4=48 by decide]
    · change (822:ZMod 1009)*3^4*a^4*b^8=(997:ZMod 1009)*a^4*b^8
      rw [show (822:ZMod 1009)*3^4=997 by decide]
    · change (35:ZMod 1009)*3^5*a^0*b^12=(433:ZMod 1009)*a^0*b^12
      rw [show (35:ZMod 1009)*3^5=433 by decide]
    · change (1:ZMod 1009)*3^5*a^2*b^10=(243:ZMod 1009)*a^2*b^10
      rw [show (1:ZMod 1009)*3^5=243 by decide]
  · rw [Finset.sum_insert (by decide : (3:Fin 30)∉({4,8,9,13,14,18,19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (4:Fin 30)∉({8,9,13,14,18,19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (8:Fin 30)∉({9,13,14,18,19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (9:Fin 30)∉({13,14,18,19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (13:Fin 30)∉({14,18,19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (14:Fin 30)∉({18,19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (18:Fin 30)∉({19,23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (19:Fin 30)∉({23,24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (23:Fin 30)∉({24,28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (24:Fin 30)∉({28,29}:Finset (Fin 30))),
    Finset.sum_insert (by decide : (28:Fin 30)∉({29}:Finset (Fin 30))),
    Finset.sum_singleton]
    rw [show termVec0 a b 3=(711:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 4=(826:ZMod 1009)*a^12*b^0 from rfl,
      show termVec0 a b 8=(966:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 9=(21:ZMod 1009)*a^10*b^2 from rfl,
      show termVec0 a b 13=(449:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 14=(443:ZMod 1009)*a^8*b^4 from rfl,
      show termVec0 a b 18=(394:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 19=(319:ZMod 1009)*a^6*b^6 from rfl,
      show termVec0 a b 23=(48:ZMod 1009)*a^2*b^10 from rfl,
      show termVec0 a b 24=(997:ZMod 1009)*a^4*b^8 from rfl,
      show termVec0 a b 28=(433:ZMod 1009)*a^0*b^12 from rfl,
      show termVec0 a b 29=(243:ZMod 1009)*a^2*b^10 from rfl]
    unfold poly0
    ring

def pointCheck (t : ZMod 1009) : Bool := decide (poly0 t 1≠0)
private theorem group0 : groupCheck pointCheck 0=true := by decide +kernel
private theorem group1 : groupCheck pointCheck 1=true := by decide +kernel
private theorem group2 : groupCheck pointCheck 2=true := by decide +kernel
private theorem group3 : groupCheck pointCheck 3=true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : poly0 t 1≠0 :=
  of_decide_eq_true (affine_of_groups pointCheck group0 group1 group2 group3 t)
theorem infinity_nonzero : system.value kernel0 1 0≠0 := by rw [value0_formula]; decide

theorem projective_covered : ∀ a b : ZMod 1009,a≠0 ∨ b≠0 →
    ∃ (sys : MonomialSystem 7 3 3 1009) (z : Fin sys.N→ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z=0 ∧ sys.value z a b≠0 := by
  apply coverage_from_representatives
  · intro t
    refine ⟨system,kernel0,kernel0_ok,?_⟩
    rw [value0_formula]
    exact affine_nonzero t
  · exact ⟨system,kernel0,kernel0_ok,infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles=∅) (hGP : G.poles=∅)
    (hj : (exceptional (centeredLabels 7) (centeredLabels 3) F G).card≤1)
    (hD : G.M=3*F.M) : False :=
  no_centered_of_projective_exclusion 7 3 3 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK7L3D3

#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.inverse_ok
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK7L3D3.no_centered
