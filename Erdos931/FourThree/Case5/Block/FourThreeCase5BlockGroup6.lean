module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5Block72CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 72) 4 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 72) 8 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 72) 12 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 72) 16 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 72) 20 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 72) 24 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 72) 28 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 72) 32 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 72) 36 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 72) 40 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 72) 44 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 72) 48 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 72) 52 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 72) 56 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 72) 60 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 72) 64 4 = true := by
  decide +kernel

theorem case5Block72CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 72) 68 2 = true := by
  decide +kernel

theorem case5Block72CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 4 4 case5Block72CoordChunk0 case5Block72CoordChunk1

theorem case5Block72CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 8 4 case5Block72CoordinatesPrefix8 case5Block72CoordChunk2

theorem case5Block72CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 12 4 case5Block72CoordinatesPrefix12 case5Block72CoordChunk3

theorem case5Block72CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 16 4 case5Block72CoordinatesPrefix16 case5Block72CoordChunk4

theorem case5Block72CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 20 4 case5Block72CoordinatesPrefix20 case5Block72CoordChunk5

theorem case5Block72CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 24 4 case5Block72CoordinatesPrefix24 case5Block72CoordChunk6

theorem case5Block72CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 28 4 case5Block72CoordinatesPrefix28 case5Block72CoordChunk7

theorem case5Block72CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 32 4 case5Block72CoordinatesPrefix32 case5Block72CoordChunk8

theorem case5Block72CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 36 4 case5Block72CoordinatesPrefix36 case5Block72CoordChunk9

theorem case5Block72CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 40 4 case5Block72CoordinatesPrefix40 case5Block72CoordChunk10

theorem case5Block72CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 44 4 case5Block72CoordinatesPrefix44 case5Block72CoordChunk11

theorem case5Block72CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 48 4 case5Block72CoordinatesPrefix48 case5Block72CoordChunk12

theorem case5Block72CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 52 4 case5Block72CoordinatesPrefix52 case5Block72CoordChunk13

theorem case5Block72CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 56 4 case5Block72CoordinatesPrefix56 case5Block72CoordChunk14

theorem case5Block72CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 60 4 case5Block72CoordinatesPrefix60 case5Block72CoordChunk15

theorem case5Block72CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 64 4 case5Block72CoordinatesPrefix64 case5Block72CoordChunk16

theorem case5Block72Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 72) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 72) 0 68 2 case5Block72CoordinatesPrefix68 case5Block72CoordChunk17

theorem case5Block72CacheLength :
    (case5LookupBlock case5BlockCache 72).length = 70 := by decide

theorem case5BlockChunk72 : case5RangeCheck case5BlockOk 72 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 72 case5Block72CacheLength case5Block72Coordinates)

theorem case5Block73CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 73) 4 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 73) 8 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 73) 12 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 73) 16 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 73) 20 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 73) 24 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 73) 28 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 73) 32 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 73) 36 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 73) 40 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 73) 44 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 73) 48 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 73) 52 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 73) 56 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 73) 60 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 73) 64 4 = true := by
  decide +kernel

theorem case5Block73CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 73) 68 2 = true := by
  decide +kernel

theorem case5Block73CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 4 4 case5Block73CoordChunk0 case5Block73CoordChunk1

theorem case5Block73CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 8 4 case5Block73CoordinatesPrefix8 case5Block73CoordChunk2

theorem case5Block73CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 12 4 case5Block73CoordinatesPrefix12 case5Block73CoordChunk3

theorem case5Block73CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 16 4 case5Block73CoordinatesPrefix16 case5Block73CoordChunk4

theorem case5Block73CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 20 4 case5Block73CoordinatesPrefix20 case5Block73CoordChunk5

theorem case5Block73CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 24 4 case5Block73CoordinatesPrefix24 case5Block73CoordChunk6

theorem case5Block73CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 28 4 case5Block73CoordinatesPrefix28 case5Block73CoordChunk7

theorem case5Block73CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 32 4 case5Block73CoordinatesPrefix32 case5Block73CoordChunk8

theorem case5Block73CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 36 4 case5Block73CoordinatesPrefix36 case5Block73CoordChunk9

theorem case5Block73CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 40 4 case5Block73CoordinatesPrefix40 case5Block73CoordChunk10

theorem case5Block73CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 44 4 case5Block73CoordinatesPrefix44 case5Block73CoordChunk11

theorem case5Block73CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 48 4 case5Block73CoordinatesPrefix48 case5Block73CoordChunk12

theorem case5Block73CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 52 4 case5Block73CoordinatesPrefix52 case5Block73CoordChunk13

theorem case5Block73CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 56 4 case5Block73CoordinatesPrefix56 case5Block73CoordChunk14

theorem case5Block73CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 60 4 case5Block73CoordinatesPrefix60 case5Block73CoordChunk15

theorem case5Block73CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 64 4 case5Block73CoordinatesPrefix64 case5Block73CoordChunk16

theorem case5Block73Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 73) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 73) 0 68 2 case5Block73CoordinatesPrefix68 case5Block73CoordChunk17

theorem case5Block73CacheLength :
    (case5LookupBlock case5BlockCache 73).length = 70 := by decide

theorem case5BlockChunk73 : case5RangeCheck case5BlockOk 73 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 73 case5Block73CacheLength case5Block73Coordinates)

theorem case5Block74CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 74) 4 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 74) 8 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 74) 12 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 74) 16 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 74) 20 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 74) 24 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 74) 28 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 74) 32 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 74) 36 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 74) 40 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 74) 44 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 74) 48 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 74) 52 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 74) 56 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 74) 60 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 74) 64 4 = true := by
  decide +kernel

theorem case5Block74CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 74) 68 2 = true := by
  decide +kernel

theorem case5Block74CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 4 4 case5Block74CoordChunk0 case5Block74CoordChunk1

theorem case5Block74CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 8 4 case5Block74CoordinatesPrefix8 case5Block74CoordChunk2

theorem case5Block74CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 12 4 case5Block74CoordinatesPrefix12 case5Block74CoordChunk3

theorem case5Block74CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 16 4 case5Block74CoordinatesPrefix16 case5Block74CoordChunk4

theorem case5Block74CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 20 4 case5Block74CoordinatesPrefix20 case5Block74CoordChunk5

theorem case5Block74CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 24 4 case5Block74CoordinatesPrefix24 case5Block74CoordChunk6

theorem case5Block74CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 28 4 case5Block74CoordinatesPrefix28 case5Block74CoordChunk7

theorem case5Block74CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 32 4 case5Block74CoordinatesPrefix32 case5Block74CoordChunk8

theorem case5Block74CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 36 4 case5Block74CoordinatesPrefix36 case5Block74CoordChunk9

theorem case5Block74CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 40 4 case5Block74CoordinatesPrefix40 case5Block74CoordChunk10

theorem case5Block74CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 44 4 case5Block74CoordinatesPrefix44 case5Block74CoordChunk11

theorem case5Block74CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 48 4 case5Block74CoordinatesPrefix48 case5Block74CoordChunk12

theorem case5Block74CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 52 4 case5Block74CoordinatesPrefix52 case5Block74CoordChunk13

theorem case5Block74CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 56 4 case5Block74CoordinatesPrefix56 case5Block74CoordChunk14

theorem case5Block74CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 60 4 case5Block74CoordinatesPrefix60 case5Block74CoordChunk15

theorem case5Block74CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 64 4 case5Block74CoordinatesPrefix64 case5Block74CoordChunk16

theorem case5Block74Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 74) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 74) 0 68 2 case5Block74CoordinatesPrefix68 case5Block74CoordChunk17

theorem case5Block74CacheLength :
    (case5LookupBlock case5BlockCache 74).length = 70 := by decide

theorem case5BlockChunk74 : case5RangeCheck case5BlockOk 74 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 74 case5Block74CacheLength case5Block74Coordinates)

theorem case5Block75CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 75) 4 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 75) 8 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 75) 12 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 75) 16 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 75) 20 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 75) 24 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 75) 28 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 75) 32 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 75) 36 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 75) 40 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 75) 44 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 75) 48 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 75) 52 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 75) 56 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 75) 60 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 75) 64 4 = true := by
  decide +kernel

theorem case5Block75CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 75) 68 2 = true := by
  decide +kernel

theorem case5Block75CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 4 4 case5Block75CoordChunk0 case5Block75CoordChunk1

theorem case5Block75CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 8 4 case5Block75CoordinatesPrefix8 case5Block75CoordChunk2

theorem case5Block75CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 12 4 case5Block75CoordinatesPrefix12 case5Block75CoordChunk3

theorem case5Block75CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 16 4 case5Block75CoordinatesPrefix16 case5Block75CoordChunk4

theorem case5Block75CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 20 4 case5Block75CoordinatesPrefix20 case5Block75CoordChunk5

theorem case5Block75CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 24 4 case5Block75CoordinatesPrefix24 case5Block75CoordChunk6

theorem case5Block75CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 28 4 case5Block75CoordinatesPrefix28 case5Block75CoordChunk7

theorem case5Block75CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 32 4 case5Block75CoordinatesPrefix32 case5Block75CoordChunk8

theorem case5Block75CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 36 4 case5Block75CoordinatesPrefix36 case5Block75CoordChunk9

theorem case5Block75CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 40 4 case5Block75CoordinatesPrefix40 case5Block75CoordChunk10

theorem case5Block75CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 44 4 case5Block75CoordinatesPrefix44 case5Block75CoordChunk11

theorem case5Block75CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 48 4 case5Block75CoordinatesPrefix48 case5Block75CoordChunk12

theorem case5Block75CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 52 4 case5Block75CoordinatesPrefix52 case5Block75CoordChunk13

theorem case5Block75CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 56 4 case5Block75CoordinatesPrefix56 case5Block75CoordChunk14

theorem case5Block75CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 60 4 case5Block75CoordinatesPrefix60 case5Block75CoordChunk15

theorem case5Block75CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 64 4 case5Block75CoordinatesPrefix64 case5Block75CoordChunk16

theorem case5Block75Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 75) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 75) 0 68 2 case5Block75CoordinatesPrefix68 case5Block75CoordChunk17

theorem case5Block75CacheLength :
    (case5LookupBlock case5BlockCache 75).length = 70 := by decide

theorem case5BlockChunk75 : case5RangeCheck case5BlockOk 75 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 75 case5Block75CacheLength case5Block75Coordinates)

theorem case5Block76CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 76) 4 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 76) 8 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 76) 12 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 76) 16 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 76) 20 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 76) 24 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 76) 28 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 76) 32 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 76) 36 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 76) 40 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 76) 44 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 76) 48 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 76) 52 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 76) 56 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 76) 60 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 76) 64 4 = true := by
  decide +kernel

theorem case5Block76CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 76) 68 2 = true := by
  decide +kernel

theorem case5Block76CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 4 4 case5Block76CoordChunk0 case5Block76CoordChunk1

theorem case5Block76CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 8 4 case5Block76CoordinatesPrefix8 case5Block76CoordChunk2

theorem case5Block76CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 12 4 case5Block76CoordinatesPrefix12 case5Block76CoordChunk3

theorem case5Block76CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 16 4 case5Block76CoordinatesPrefix16 case5Block76CoordChunk4

theorem case5Block76CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 20 4 case5Block76CoordinatesPrefix20 case5Block76CoordChunk5

theorem case5Block76CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 24 4 case5Block76CoordinatesPrefix24 case5Block76CoordChunk6

theorem case5Block76CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 28 4 case5Block76CoordinatesPrefix28 case5Block76CoordChunk7

theorem case5Block76CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 32 4 case5Block76CoordinatesPrefix32 case5Block76CoordChunk8

theorem case5Block76CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 36 4 case5Block76CoordinatesPrefix36 case5Block76CoordChunk9

theorem case5Block76CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 40 4 case5Block76CoordinatesPrefix40 case5Block76CoordChunk10

theorem case5Block76CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 44 4 case5Block76CoordinatesPrefix44 case5Block76CoordChunk11

theorem case5Block76CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 48 4 case5Block76CoordinatesPrefix48 case5Block76CoordChunk12

theorem case5Block76CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 52 4 case5Block76CoordinatesPrefix52 case5Block76CoordChunk13

theorem case5Block76CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 56 4 case5Block76CoordinatesPrefix56 case5Block76CoordChunk14

theorem case5Block76CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 60 4 case5Block76CoordinatesPrefix60 case5Block76CoordChunk15

theorem case5Block76CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 64 4 case5Block76CoordinatesPrefix64 case5Block76CoordChunk16

theorem case5Block76Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 76) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 76) 0 68 2 case5Block76CoordinatesPrefix68 case5Block76CoordChunk17

theorem case5Block76CacheLength :
    (case5LookupBlock case5BlockCache 76).length = 70 := by decide

theorem case5BlockChunk76 : case5RangeCheck case5BlockOk 76 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 76 case5Block76CacheLength case5Block76Coordinates)

theorem case5Block77CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 77) 4 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 77) 8 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 77) 12 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 77) 16 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 77) 20 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 77) 24 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 77) 28 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 77) 32 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 77) 36 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 77) 40 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 77) 44 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 77) 48 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 77) 52 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 77) 56 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 77) 60 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 77) 64 4 = true := by
  decide +kernel

theorem case5Block77CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 77) 68 2 = true := by
  decide +kernel

theorem case5Block77CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 4 4 case5Block77CoordChunk0 case5Block77CoordChunk1

theorem case5Block77CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 8 4 case5Block77CoordinatesPrefix8 case5Block77CoordChunk2

theorem case5Block77CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 12 4 case5Block77CoordinatesPrefix12 case5Block77CoordChunk3

theorem case5Block77CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 16 4 case5Block77CoordinatesPrefix16 case5Block77CoordChunk4

theorem case5Block77CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 20 4 case5Block77CoordinatesPrefix20 case5Block77CoordChunk5

theorem case5Block77CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 24 4 case5Block77CoordinatesPrefix24 case5Block77CoordChunk6

theorem case5Block77CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 28 4 case5Block77CoordinatesPrefix28 case5Block77CoordChunk7

theorem case5Block77CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 32 4 case5Block77CoordinatesPrefix32 case5Block77CoordChunk8

theorem case5Block77CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 36 4 case5Block77CoordinatesPrefix36 case5Block77CoordChunk9

theorem case5Block77CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 40 4 case5Block77CoordinatesPrefix40 case5Block77CoordChunk10

theorem case5Block77CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 44 4 case5Block77CoordinatesPrefix44 case5Block77CoordChunk11

theorem case5Block77CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 48 4 case5Block77CoordinatesPrefix48 case5Block77CoordChunk12

theorem case5Block77CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 52 4 case5Block77CoordinatesPrefix52 case5Block77CoordChunk13

theorem case5Block77CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 56 4 case5Block77CoordinatesPrefix56 case5Block77CoordChunk14

theorem case5Block77CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 60 4 case5Block77CoordinatesPrefix60 case5Block77CoordChunk15

theorem case5Block77CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 64 4 case5Block77CoordinatesPrefix64 case5Block77CoordChunk16

theorem case5Block77Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 77) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 77) 0 68 2 case5Block77CoordinatesPrefix68 case5Block77CoordChunk17

theorem case5Block77CacheLength :
    (case5LookupBlock case5BlockCache 77).length = 70 := by decide

theorem case5BlockChunk77 : case5RangeCheck case5BlockOk 77 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 77 case5Block77CacheLength case5Block77Coordinates)

theorem case5Block78CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 78) 4 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 78) 8 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 78) 12 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 78) 16 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 78) 20 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 78) 24 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 78) 28 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 78) 32 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 78) 36 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 78) 40 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 78) 44 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 78) 48 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 78) 52 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 78) 56 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 78) 60 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 78) 64 4 = true := by
  decide +kernel

theorem case5Block78CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 78) 68 2 = true := by
  decide +kernel

theorem case5Block78CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 4 4 case5Block78CoordChunk0 case5Block78CoordChunk1

theorem case5Block78CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 8 4 case5Block78CoordinatesPrefix8 case5Block78CoordChunk2

theorem case5Block78CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 12 4 case5Block78CoordinatesPrefix12 case5Block78CoordChunk3

theorem case5Block78CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 16 4 case5Block78CoordinatesPrefix16 case5Block78CoordChunk4

theorem case5Block78CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 20 4 case5Block78CoordinatesPrefix20 case5Block78CoordChunk5

theorem case5Block78CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 24 4 case5Block78CoordinatesPrefix24 case5Block78CoordChunk6

theorem case5Block78CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 28 4 case5Block78CoordinatesPrefix28 case5Block78CoordChunk7

theorem case5Block78CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 32 4 case5Block78CoordinatesPrefix32 case5Block78CoordChunk8

theorem case5Block78CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 36 4 case5Block78CoordinatesPrefix36 case5Block78CoordChunk9

theorem case5Block78CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 40 4 case5Block78CoordinatesPrefix40 case5Block78CoordChunk10

theorem case5Block78CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 44 4 case5Block78CoordinatesPrefix44 case5Block78CoordChunk11

theorem case5Block78CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 48 4 case5Block78CoordinatesPrefix48 case5Block78CoordChunk12

theorem case5Block78CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 52 4 case5Block78CoordinatesPrefix52 case5Block78CoordChunk13

theorem case5Block78CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 56 4 case5Block78CoordinatesPrefix56 case5Block78CoordChunk14

theorem case5Block78CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 60 4 case5Block78CoordinatesPrefix60 case5Block78CoordChunk15

theorem case5Block78CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 64 4 case5Block78CoordinatesPrefix64 case5Block78CoordChunk16

theorem case5Block78Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 78) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 78) 0 68 2 case5Block78CoordinatesPrefix68 case5Block78CoordChunk17

theorem case5Block78CacheLength :
    (case5LookupBlock case5BlockCache 78).length = 70 := by decide

theorem case5BlockChunk78 : case5RangeCheck case5BlockOk 78 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 78 case5Block78CacheLength case5Block78Coordinates)

theorem case5Block79CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 79) 4 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 79) 8 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 79) 12 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 79) 16 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 79) 20 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 79) 24 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 79) 28 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 79) 32 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 79) 36 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 79) 40 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 79) 44 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 79) 48 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 79) 52 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 79) 56 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 79) 60 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 79) 64 4 = true := by
  decide +kernel

theorem case5Block79CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 79) 68 2 = true := by
  decide +kernel

theorem case5Block79CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 4 4 case5Block79CoordChunk0 case5Block79CoordChunk1

theorem case5Block79CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 8 4 case5Block79CoordinatesPrefix8 case5Block79CoordChunk2

theorem case5Block79CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 12 4 case5Block79CoordinatesPrefix12 case5Block79CoordChunk3

theorem case5Block79CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 16 4 case5Block79CoordinatesPrefix16 case5Block79CoordChunk4

theorem case5Block79CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 20 4 case5Block79CoordinatesPrefix20 case5Block79CoordChunk5

theorem case5Block79CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 24 4 case5Block79CoordinatesPrefix24 case5Block79CoordChunk6

theorem case5Block79CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 28 4 case5Block79CoordinatesPrefix28 case5Block79CoordChunk7

theorem case5Block79CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 32 4 case5Block79CoordinatesPrefix32 case5Block79CoordChunk8

theorem case5Block79CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 36 4 case5Block79CoordinatesPrefix36 case5Block79CoordChunk9

theorem case5Block79CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 40 4 case5Block79CoordinatesPrefix40 case5Block79CoordChunk10

theorem case5Block79CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 44 4 case5Block79CoordinatesPrefix44 case5Block79CoordChunk11

theorem case5Block79CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 48 4 case5Block79CoordinatesPrefix48 case5Block79CoordChunk12

theorem case5Block79CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 52 4 case5Block79CoordinatesPrefix52 case5Block79CoordChunk13

theorem case5Block79CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 56 4 case5Block79CoordinatesPrefix56 case5Block79CoordChunk14

theorem case5Block79CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 60 4 case5Block79CoordinatesPrefix60 case5Block79CoordChunk15

theorem case5Block79CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 64 4 case5Block79CoordinatesPrefix64 case5Block79CoordChunk16

theorem case5Block79Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 79) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 79) 0 68 2 case5Block79CoordinatesPrefix68 case5Block79CoordChunk17

theorem case5Block79CacheLength :
    (case5LookupBlock case5BlockCache 79).length = 70 := by decide

theorem case5BlockChunk79 : case5RangeCheck case5BlockOk 79 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 79 case5Block79CacheLength case5Block79Coordinates)

theorem case5Block80CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 80) 4 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 80) 8 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 80) 12 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 80) 16 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 80) 20 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 80) 24 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 80) 28 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 80) 32 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 80) 36 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 80) 40 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 80) 44 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 80) 48 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 80) 52 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 80) 56 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 80) 60 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 80) 64 4 = true := by
  decide +kernel

theorem case5Block80CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 80) 68 2 = true := by
  decide +kernel

theorem case5Block80CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 4 4 case5Block80CoordChunk0 case5Block80CoordChunk1

theorem case5Block80CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 8 4 case5Block80CoordinatesPrefix8 case5Block80CoordChunk2

theorem case5Block80CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 12 4 case5Block80CoordinatesPrefix12 case5Block80CoordChunk3

theorem case5Block80CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 16 4 case5Block80CoordinatesPrefix16 case5Block80CoordChunk4

theorem case5Block80CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 20 4 case5Block80CoordinatesPrefix20 case5Block80CoordChunk5

theorem case5Block80CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 24 4 case5Block80CoordinatesPrefix24 case5Block80CoordChunk6

theorem case5Block80CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 28 4 case5Block80CoordinatesPrefix28 case5Block80CoordChunk7

theorem case5Block80CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 32 4 case5Block80CoordinatesPrefix32 case5Block80CoordChunk8

theorem case5Block80CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 36 4 case5Block80CoordinatesPrefix36 case5Block80CoordChunk9

theorem case5Block80CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 40 4 case5Block80CoordinatesPrefix40 case5Block80CoordChunk10

theorem case5Block80CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 44 4 case5Block80CoordinatesPrefix44 case5Block80CoordChunk11

theorem case5Block80CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 48 4 case5Block80CoordinatesPrefix48 case5Block80CoordChunk12

theorem case5Block80CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 52 4 case5Block80CoordinatesPrefix52 case5Block80CoordChunk13

theorem case5Block80CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 56 4 case5Block80CoordinatesPrefix56 case5Block80CoordChunk14

theorem case5Block80CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 60 4 case5Block80CoordinatesPrefix60 case5Block80CoordChunk15

theorem case5Block80CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 64 4 case5Block80CoordinatesPrefix64 case5Block80CoordChunk16

theorem case5Block80Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 80) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 80) 0 68 2 case5Block80CoordinatesPrefix68 case5Block80CoordChunk17

theorem case5Block80CacheLength :
    (case5LookupBlock case5BlockCache 80).length = 70 := by decide

theorem case5BlockChunk80 : case5RangeCheck case5BlockOk 80 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 80 case5Block80CacheLength case5Block80Coordinates)

theorem case5Block81CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 81) 4 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 81) 8 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 81) 12 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 81) 16 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 81) 20 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 81) 24 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 81) 28 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 81) 32 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 81) 36 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 81) 40 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 81) 44 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 81) 48 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 81) 52 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 81) 56 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 81) 60 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 81) 64 4 = true := by
  decide +kernel

theorem case5Block81CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 81) 68 2 = true := by
  decide +kernel

theorem case5Block81CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 4 4 case5Block81CoordChunk0 case5Block81CoordChunk1

theorem case5Block81CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 8 4 case5Block81CoordinatesPrefix8 case5Block81CoordChunk2

theorem case5Block81CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 12 4 case5Block81CoordinatesPrefix12 case5Block81CoordChunk3

theorem case5Block81CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 16 4 case5Block81CoordinatesPrefix16 case5Block81CoordChunk4

theorem case5Block81CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 20 4 case5Block81CoordinatesPrefix20 case5Block81CoordChunk5

theorem case5Block81CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 24 4 case5Block81CoordinatesPrefix24 case5Block81CoordChunk6

theorem case5Block81CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 28 4 case5Block81CoordinatesPrefix28 case5Block81CoordChunk7

theorem case5Block81CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 32 4 case5Block81CoordinatesPrefix32 case5Block81CoordChunk8

theorem case5Block81CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 36 4 case5Block81CoordinatesPrefix36 case5Block81CoordChunk9

theorem case5Block81CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 40 4 case5Block81CoordinatesPrefix40 case5Block81CoordChunk10

theorem case5Block81CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 44 4 case5Block81CoordinatesPrefix44 case5Block81CoordChunk11

theorem case5Block81CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 48 4 case5Block81CoordinatesPrefix48 case5Block81CoordChunk12

theorem case5Block81CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 52 4 case5Block81CoordinatesPrefix52 case5Block81CoordChunk13

theorem case5Block81CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 56 4 case5Block81CoordinatesPrefix56 case5Block81CoordChunk14

theorem case5Block81CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 60 4 case5Block81CoordinatesPrefix60 case5Block81CoordChunk15

theorem case5Block81CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 64 4 case5Block81CoordinatesPrefix64 case5Block81CoordChunk16

theorem case5Block81Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 81) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 81) 0 68 2 case5Block81CoordinatesPrefix68 case5Block81CoordChunk17

theorem case5Block81CacheLength :
    (case5LookupBlock case5BlockCache 81).length = 70 := by decide

theorem case5BlockChunk81 : case5RangeCheck case5BlockOk 81 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 81 case5Block81CacheLength case5Block81Coordinates)

theorem case5Block82CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 82) 4 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 82) 8 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 82) 12 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 82) 16 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 82) 20 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 82) 24 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 82) 28 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 82) 32 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 82) 36 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 82) 40 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 82) 44 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 82) 48 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 82) 52 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 82) 56 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 82) 60 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 82) 64 4 = true := by
  decide +kernel

theorem case5Block82CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 82) 68 2 = true := by
  decide +kernel

theorem case5Block82CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 4 4 case5Block82CoordChunk0 case5Block82CoordChunk1

theorem case5Block82CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 8 4 case5Block82CoordinatesPrefix8 case5Block82CoordChunk2

theorem case5Block82CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 12 4 case5Block82CoordinatesPrefix12 case5Block82CoordChunk3

theorem case5Block82CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 16 4 case5Block82CoordinatesPrefix16 case5Block82CoordChunk4

theorem case5Block82CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 20 4 case5Block82CoordinatesPrefix20 case5Block82CoordChunk5

theorem case5Block82CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 24 4 case5Block82CoordinatesPrefix24 case5Block82CoordChunk6

theorem case5Block82CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 28 4 case5Block82CoordinatesPrefix28 case5Block82CoordChunk7

theorem case5Block82CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 32 4 case5Block82CoordinatesPrefix32 case5Block82CoordChunk8

theorem case5Block82CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 36 4 case5Block82CoordinatesPrefix36 case5Block82CoordChunk9

theorem case5Block82CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 40 4 case5Block82CoordinatesPrefix40 case5Block82CoordChunk10

theorem case5Block82CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 44 4 case5Block82CoordinatesPrefix44 case5Block82CoordChunk11

theorem case5Block82CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 48 4 case5Block82CoordinatesPrefix48 case5Block82CoordChunk12

theorem case5Block82CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 52 4 case5Block82CoordinatesPrefix52 case5Block82CoordChunk13

theorem case5Block82CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 56 4 case5Block82CoordinatesPrefix56 case5Block82CoordChunk14

theorem case5Block82CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 60 4 case5Block82CoordinatesPrefix60 case5Block82CoordChunk15

theorem case5Block82CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 64 4 case5Block82CoordinatesPrefix64 case5Block82CoordChunk16

theorem case5Block82Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 82) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 82) 0 68 2 case5Block82CoordinatesPrefix68 case5Block82CoordChunk17

theorem case5Block82CacheLength :
    (case5LookupBlock case5BlockCache 82).length = 70 := by decide

theorem case5BlockChunk82 : case5RangeCheck case5BlockOk 82 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 82 case5Block82CacheLength case5Block82Coordinates)

theorem case5Block83CoordChunk0 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk1 :
    case5RangeCheck (case5BlockCoordinateOK 83) 4 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk2 :
    case5RangeCheck (case5BlockCoordinateOK 83) 8 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk3 :
    case5RangeCheck (case5BlockCoordinateOK 83) 12 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk4 :
    case5RangeCheck (case5BlockCoordinateOK 83) 16 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk5 :
    case5RangeCheck (case5BlockCoordinateOK 83) 20 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk6 :
    case5RangeCheck (case5BlockCoordinateOK 83) 24 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk7 :
    case5RangeCheck (case5BlockCoordinateOK 83) 28 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk8 :
    case5RangeCheck (case5BlockCoordinateOK 83) 32 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk9 :
    case5RangeCheck (case5BlockCoordinateOK 83) 36 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk10 :
    case5RangeCheck (case5BlockCoordinateOK 83) 40 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk11 :
    case5RangeCheck (case5BlockCoordinateOK 83) 44 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk12 :
    case5RangeCheck (case5BlockCoordinateOK 83) 48 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk13 :
    case5RangeCheck (case5BlockCoordinateOK 83) 52 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk14 :
    case5RangeCheck (case5BlockCoordinateOK 83) 56 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk15 :
    case5RangeCheck (case5BlockCoordinateOK 83) 60 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk16 :
    case5RangeCheck (case5BlockCoordinateOK 83) 64 4 = true := by
  decide +kernel

theorem case5Block83CoordChunk17 :
    case5RangeCheck (case5BlockCoordinateOK 83) 68 2 = true := by
  decide +kernel

theorem case5Block83CoordinatesPrefix8 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 8 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 4 4 case5Block83CoordChunk0 case5Block83CoordChunk1

theorem case5Block83CoordinatesPrefix12 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 12 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 8 4 case5Block83CoordinatesPrefix8 case5Block83CoordChunk2

theorem case5Block83CoordinatesPrefix16 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 16 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 12 4 case5Block83CoordinatesPrefix12 case5Block83CoordChunk3

theorem case5Block83CoordinatesPrefix20 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 20 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 16 4 case5Block83CoordinatesPrefix16 case5Block83CoordChunk4

theorem case5Block83CoordinatesPrefix24 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 24 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 20 4 case5Block83CoordinatesPrefix20 case5Block83CoordChunk5

theorem case5Block83CoordinatesPrefix28 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 28 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 24 4 case5Block83CoordinatesPrefix24 case5Block83CoordChunk6

theorem case5Block83CoordinatesPrefix32 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 32 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 28 4 case5Block83CoordinatesPrefix28 case5Block83CoordChunk7

theorem case5Block83CoordinatesPrefix36 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 36 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 32 4 case5Block83CoordinatesPrefix32 case5Block83CoordChunk8

theorem case5Block83CoordinatesPrefix40 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 40 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 36 4 case5Block83CoordinatesPrefix36 case5Block83CoordChunk9

theorem case5Block83CoordinatesPrefix44 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 44 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 40 4 case5Block83CoordinatesPrefix40 case5Block83CoordChunk10

theorem case5Block83CoordinatesPrefix48 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 48 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 44 4 case5Block83CoordinatesPrefix44 case5Block83CoordChunk11

theorem case5Block83CoordinatesPrefix52 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 52 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 48 4 case5Block83CoordinatesPrefix48 case5Block83CoordChunk12

theorem case5Block83CoordinatesPrefix56 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 56 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 52 4 case5Block83CoordinatesPrefix52 case5Block83CoordChunk13

theorem case5Block83CoordinatesPrefix60 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 60 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 56 4 case5Block83CoordinatesPrefix56 case5Block83CoordChunk14

theorem case5Block83CoordinatesPrefix64 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 64 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 60 4 case5Block83CoordinatesPrefix60 case5Block83CoordChunk15

theorem case5Block83CoordinatesPrefix68 :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 68 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 64 4 case5Block83CoordinatesPrefix64 case5Block83CoordChunk16

theorem case5Block83Coordinates :
    case5RangeCheck (case5BlockCoordinateOK 83) 0 70 = true :=
  case5RangeCheck_join (case5BlockCoordinateOK 83) 0 68 2 case5Block83CoordinatesPrefix68 case5Block83CoordChunk17

theorem case5Block83CacheLength :
    (case5LookupBlock case5BlockCache 83).length = 70 := by decide

theorem case5BlockChunk83 : case5RangeCheck case5BlockOk 83 1 = true :=
  case5RangeCheck_one _ _ (case5BlockOK_of_coords 83 case5Block83CacheLength case5Block83Coordinates)

end Conjectures.Erdos.P931.FourThree
