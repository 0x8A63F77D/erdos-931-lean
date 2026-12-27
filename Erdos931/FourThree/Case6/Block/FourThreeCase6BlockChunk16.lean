module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block16FastCheck : case6BlockOk 16 = true :=
  case6FastBlock_sound 16 (by decide +kernel)

theorem case6Block16CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 4 = true :=
  case6Coordinates_of_block 16 0 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 16) 4 4 = true :=
  case6Coordinates_of_block 16 4 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 16) 8 4 = true :=
  case6Coordinates_of_block 16 8 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 16) 12 4 = true :=
  case6Coordinates_of_block 16 12 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 16) 16 4 = true :=
  case6Coordinates_of_block 16 16 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 16) 20 4 = true :=
  case6Coordinates_of_block 16 20 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 16) 24 4 = true :=
  case6Coordinates_of_block 16 24 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 16) 28 4 = true :=
  case6Coordinates_of_block 16 28 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 16) 32 4 = true :=
  case6Coordinates_of_block 16 32 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 16) 36 4 = true :=
  case6Coordinates_of_block 16 36 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 16) 40 4 = true :=
  case6Coordinates_of_block 16 40 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 16) 44 4 = true :=
  case6Coordinates_of_block 16 44 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 16) 48 4 = true :=
  case6Coordinates_of_block 16 48 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 16) 52 4 = true :=
  case6Coordinates_of_block 16 52 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 16) 56 4 = true :=
  case6Coordinates_of_block 16 56 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 16) 60 4 = true :=
  case6Coordinates_of_block 16 60 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 16) 64 4 = true :=
  case6Coordinates_of_block 16 64 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 16) 68 4 = true :=
  case6Coordinates_of_block 16 68 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 16) 72 4 = true :=
  case6Coordinates_of_block 16 72 4 case6Block16FastCheck (by decide)

theorem case6Block16CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 16) 76 1 = true :=
  case6Coordinates_of_block 16 76 1 case6Block16FastCheck (by decide)

theorem case6Block16CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 4 4 case6Block16CoordChunk0 case6Block16CoordChunk1

theorem case6Block16CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 8 4 case6Block16CoordinatesPrefix8 case6Block16CoordChunk2

theorem case6Block16CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 12 4 case6Block16CoordinatesPrefix12 case6Block16CoordChunk3

theorem case6Block16CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 16 4 case6Block16CoordinatesPrefix16 case6Block16CoordChunk4

theorem case6Block16CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 20 4 case6Block16CoordinatesPrefix20 case6Block16CoordChunk5

theorem case6Block16CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 24 4 case6Block16CoordinatesPrefix24 case6Block16CoordChunk6

theorem case6Block16CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 28 4 case6Block16CoordinatesPrefix28 case6Block16CoordChunk7

theorem case6Block16CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 32 4 case6Block16CoordinatesPrefix32 case6Block16CoordChunk8

theorem case6Block16CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 36 4 case6Block16CoordinatesPrefix36 case6Block16CoordChunk9

theorem case6Block16CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 40 4 case6Block16CoordinatesPrefix40 case6Block16CoordChunk10

theorem case6Block16CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 44 4 case6Block16CoordinatesPrefix44 case6Block16CoordChunk11

theorem case6Block16CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 48 4 case6Block16CoordinatesPrefix48 case6Block16CoordChunk12

theorem case6Block16CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 52 4 case6Block16CoordinatesPrefix52 case6Block16CoordChunk13

theorem case6Block16CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 56 4 case6Block16CoordinatesPrefix56 case6Block16CoordChunk14

theorem case6Block16CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 60 4 case6Block16CoordinatesPrefix60 case6Block16CoordChunk15

theorem case6Block16CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 64 4 case6Block16CoordinatesPrefix64 case6Block16CoordChunk16

theorem case6Block16CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 68 4 case6Block16CoordinatesPrefix68 case6Block16CoordChunk17

theorem case6Block16CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 72 4 case6Block16CoordinatesPrefix72 case6Block16CoordChunk18

theorem case6Block16Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 16) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 16) 0 76 1 case6Block16CoordinatesPrefix76 case6Block16CoordChunk19

theorem case6Block16CacheLength :
    (case6LookupBlock case6BlockCache 16).length = 77 := by decide

theorem case6BlockChunk16 : case6RangeCheck case6BlockOk 16 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 16 case6Block16CacheLength case6Block16Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block17FastCheck : case6BlockOk 17 = true :=
  case6FastBlock_sound 17 (by decide +kernel)

theorem case6Block17CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 4 = true :=
  case6Coordinates_of_block 17 0 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 17) 4 4 = true :=
  case6Coordinates_of_block 17 4 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 17) 8 4 = true :=
  case6Coordinates_of_block 17 8 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 17) 12 4 = true :=
  case6Coordinates_of_block 17 12 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 17) 16 4 = true :=
  case6Coordinates_of_block 17 16 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 17) 20 4 = true :=
  case6Coordinates_of_block 17 20 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 17) 24 4 = true :=
  case6Coordinates_of_block 17 24 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 17) 28 4 = true :=
  case6Coordinates_of_block 17 28 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 17) 32 4 = true :=
  case6Coordinates_of_block 17 32 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 17) 36 4 = true :=
  case6Coordinates_of_block 17 36 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 17) 40 4 = true :=
  case6Coordinates_of_block 17 40 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 17) 44 4 = true :=
  case6Coordinates_of_block 17 44 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 17) 48 4 = true :=
  case6Coordinates_of_block 17 48 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 17) 52 4 = true :=
  case6Coordinates_of_block 17 52 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 17) 56 4 = true :=
  case6Coordinates_of_block 17 56 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 17) 60 4 = true :=
  case6Coordinates_of_block 17 60 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 17) 64 4 = true :=
  case6Coordinates_of_block 17 64 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 17) 68 4 = true :=
  case6Coordinates_of_block 17 68 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 17) 72 4 = true :=
  case6Coordinates_of_block 17 72 4 case6Block17FastCheck (by decide)

theorem case6Block17CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 17) 76 1 = true :=
  case6Coordinates_of_block 17 76 1 case6Block17FastCheck (by decide)

theorem case6Block17CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 4 4 case6Block17CoordChunk0 case6Block17CoordChunk1

theorem case6Block17CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 8 4 case6Block17CoordinatesPrefix8 case6Block17CoordChunk2

theorem case6Block17CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 12 4 case6Block17CoordinatesPrefix12 case6Block17CoordChunk3

theorem case6Block17CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 16 4 case6Block17CoordinatesPrefix16 case6Block17CoordChunk4

theorem case6Block17CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 20 4 case6Block17CoordinatesPrefix20 case6Block17CoordChunk5

theorem case6Block17CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 24 4 case6Block17CoordinatesPrefix24 case6Block17CoordChunk6

theorem case6Block17CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 28 4 case6Block17CoordinatesPrefix28 case6Block17CoordChunk7

theorem case6Block17CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 32 4 case6Block17CoordinatesPrefix32 case6Block17CoordChunk8

theorem case6Block17CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 36 4 case6Block17CoordinatesPrefix36 case6Block17CoordChunk9

theorem case6Block17CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 40 4 case6Block17CoordinatesPrefix40 case6Block17CoordChunk10

theorem case6Block17CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 44 4 case6Block17CoordinatesPrefix44 case6Block17CoordChunk11

theorem case6Block17CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 48 4 case6Block17CoordinatesPrefix48 case6Block17CoordChunk12

theorem case6Block17CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 52 4 case6Block17CoordinatesPrefix52 case6Block17CoordChunk13

theorem case6Block17CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 56 4 case6Block17CoordinatesPrefix56 case6Block17CoordChunk14

theorem case6Block17CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 60 4 case6Block17CoordinatesPrefix60 case6Block17CoordChunk15

theorem case6Block17CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 64 4 case6Block17CoordinatesPrefix64 case6Block17CoordChunk16

theorem case6Block17CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 68 4 case6Block17CoordinatesPrefix68 case6Block17CoordChunk17

theorem case6Block17CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 72 4 case6Block17CoordinatesPrefix72 case6Block17CoordChunk18

theorem case6Block17Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 17) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 17) 0 76 1 case6Block17CoordinatesPrefix76 case6Block17CoordChunk19

theorem case6Block17CacheLength :
    (case6LookupBlock case6BlockCache 17).length = 77 := by decide

theorem case6BlockChunk17 : case6RangeCheck case6BlockOk 17 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 17 case6Block17CacheLength case6Block17Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block18FastCheck : case6BlockOk 18 = true :=
  case6FastBlock_sound 18 (by decide +kernel)

theorem case6Block18CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 4 = true :=
  case6Coordinates_of_block 18 0 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 18) 4 4 = true :=
  case6Coordinates_of_block 18 4 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 18) 8 4 = true :=
  case6Coordinates_of_block 18 8 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 18) 12 4 = true :=
  case6Coordinates_of_block 18 12 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 18) 16 4 = true :=
  case6Coordinates_of_block 18 16 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 18) 20 4 = true :=
  case6Coordinates_of_block 18 20 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 18) 24 4 = true :=
  case6Coordinates_of_block 18 24 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 18) 28 4 = true :=
  case6Coordinates_of_block 18 28 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 18) 32 4 = true :=
  case6Coordinates_of_block 18 32 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 18) 36 4 = true :=
  case6Coordinates_of_block 18 36 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 18) 40 4 = true :=
  case6Coordinates_of_block 18 40 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 18) 44 4 = true :=
  case6Coordinates_of_block 18 44 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 18) 48 4 = true :=
  case6Coordinates_of_block 18 48 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 18) 52 4 = true :=
  case6Coordinates_of_block 18 52 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 18) 56 4 = true :=
  case6Coordinates_of_block 18 56 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 18) 60 4 = true :=
  case6Coordinates_of_block 18 60 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 18) 64 4 = true :=
  case6Coordinates_of_block 18 64 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 18) 68 4 = true :=
  case6Coordinates_of_block 18 68 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 18) 72 4 = true :=
  case6Coordinates_of_block 18 72 4 case6Block18FastCheck (by decide)

theorem case6Block18CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 18) 76 1 = true :=
  case6Coordinates_of_block 18 76 1 case6Block18FastCheck (by decide)

theorem case6Block18CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 4 4 case6Block18CoordChunk0 case6Block18CoordChunk1

theorem case6Block18CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 8 4 case6Block18CoordinatesPrefix8 case6Block18CoordChunk2

theorem case6Block18CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 12 4 case6Block18CoordinatesPrefix12 case6Block18CoordChunk3

theorem case6Block18CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 16 4 case6Block18CoordinatesPrefix16 case6Block18CoordChunk4

theorem case6Block18CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 20 4 case6Block18CoordinatesPrefix20 case6Block18CoordChunk5

theorem case6Block18CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 24 4 case6Block18CoordinatesPrefix24 case6Block18CoordChunk6

theorem case6Block18CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 28 4 case6Block18CoordinatesPrefix28 case6Block18CoordChunk7

theorem case6Block18CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 32 4 case6Block18CoordinatesPrefix32 case6Block18CoordChunk8

theorem case6Block18CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 36 4 case6Block18CoordinatesPrefix36 case6Block18CoordChunk9

theorem case6Block18CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 40 4 case6Block18CoordinatesPrefix40 case6Block18CoordChunk10

theorem case6Block18CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 44 4 case6Block18CoordinatesPrefix44 case6Block18CoordChunk11

theorem case6Block18CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 48 4 case6Block18CoordinatesPrefix48 case6Block18CoordChunk12

theorem case6Block18CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 52 4 case6Block18CoordinatesPrefix52 case6Block18CoordChunk13

theorem case6Block18CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 56 4 case6Block18CoordinatesPrefix56 case6Block18CoordChunk14

theorem case6Block18CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 60 4 case6Block18CoordinatesPrefix60 case6Block18CoordChunk15

theorem case6Block18CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 64 4 case6Block18CoordinatesPrefix64 case6Block18CoordChunk16

theorem case6Block18CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 68 4 case6Block18CoordinatesPrefix68 case6Block18CoordChunk17

theorem case6Block18CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 72 4 case6Block18CoordinatesPrefix72 case6Block18CoordChunk18

theorem case6Block18Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 18) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 18) 0 76 1 case6Block18CoordinatesPrefix76 case6Block18CoordChunk19

theorem case6Block18CacheLength :
    (case6LookupBlock case6BlockCache 18).length = 77 := by decide

theorem case6BlockChunk18 : case6RangeCheck case6BlockOk 18 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 18 case6Block18CacheLength case6Block18Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block19FastCheck : case6BlockOk 19 = true :=
  case6FastBlock_sound 19 (by decide +kernel)

theorem case6Block19CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 4 = true :=
  case6Coordinates_of_block 19 0 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 19) 4 4 = true :=
  case6Coordinates_of_block 19 4 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 19) 8 4 = true :=
  case6Coordinates_of_block 19 8 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 19) 12 4 = true :=
  case6Coordinates_of_block 19 12 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 19) 16 4 = true :=
  case6Coordinates_of_block 19 16 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 19) 20 4 = true :=
  case6Coordinates_of_block 19 20 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 19) 24 4 = true :=
  case6Coordinates_of_block 19 24 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 19) 28 4 = true :=
  case6Coordinates_of_block 19 28 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 19) 32 4 = true :=
  case6Coordinates_of_block 19 32 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 19) 36 4 = true :=
  case6Coordinates_of_block 19 36 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 19) 40 4 = true :=
  case6Coordinates_of_block 19 40 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 19) 44 4 = true :=
  case6Coordinates_of_block 19 44 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 19) 48 4 = true :=
  case6Coordinates_of_block 19 48 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 19) 52 4 = true :=
  case6Coordinates_of_block 19 52 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 19) 56 4 = true :=
  case6Coordinates_of_block 19 56 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 19) 60 4 = true :=
  case6Coordinates_of_block 19 60 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 19) 64 4 = true :=
  case6Coordinates_of_block 19 64 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 19) 68 4 = true :=
  case6Coordinates_of_block 19 68 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 19) 72 4 = true :=
  case6Coordinates_of_block 19 72 4 case6Block19FastCheck (by decide)

theorem case6Block19CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 19) 76 1 = true :=
  case6Coordinates_of_block 19 76 1 case6Block19FastCheck (by decide)

theorem case6Block19CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 4 4 case6Block19CoordChunk0 case6Block19CoordChunk1

theorem case6Block19CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 8 4 case6Block19CoordinatesPrefix8 case6Block19CoordChunk2

theorem case6Block19CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 12 4 case6Block19CoordinatesPrefix12 case6Block19CoordChunk3

theorem case6Block19CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 16 4 case6Block19CoordinatesPrefix16 case6Block19CoordChunk4

theorem case6Block19CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 20 4 case6Block19CoordinatesPrefix20 case6Block19CoordChunk5

theorem case6Block19CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 24 4 case6Block19CoordinatesPrefix24 case6Block19CoordChunk6

theorem case6Block19CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 28 4 case6Block19CoordinatesPrefix28 case6Block19CoordChunk7

theorem case6Block19CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 32 4 case6Block19CoordinatesPrefix32 case6Block19CoordChunk8

theorem case6Block19CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 36 4 case6Block19CoordinatesPrefix36 case6Block19CoordChunk9

theorem case6Block19CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 40 4 case6Block19CoordinatesPrefix40 case6Block19CoordChunk10

theorem case6Block19CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 44 4 case6Block19CoordinatesPrefix44 case6Block19CoordChunk11

theorem case6Block19CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 48 4 case6Block19CoordinatesPrefix48 case6Block19CoordChunk12

theorem case6Block19CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 52 4 case6Block19CoordinatesPrefix52 case6Block19CoordChunk13

theorem case6Block19CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 56 4 case6Block19CoordinatesPrefix56 case6Block19CoordChunk14

theorem case6Block19CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 60 4 case6Block19CoordinatesPrefix60 case6Block19CoordChunk15

theorem case6Block19CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 64 4 case6Block19CoordinatesPrefix64 case6Block19CoordChunk16

theorem case6Block19CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 68 4 case6Block19CoordinatesPrefix68 case6Block19CoordChunk17

theorem case6Block19CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 72 4 case6Block19CoordinatesPrefix72 case6Block19CoordChunk18

theorem case6Block19Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 19) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 19) 0 76 1 case6Block19CoordinatesPrefix76 case6Block19CoordChunk19

theorem case6Block19CacheLength :
    (case6LookupBlock case6BlockCache 19).length = 77 := by decide

theorem case6BlockChunk19 : case6RangeCheck case6BlockOk 19 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 19 case6Block19CacheLength case6Block19Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block20FastCheck : case6BlockOk 20 = true :=
  case6FastBlock_sound 20 (by decide +kernel)

theorem case6Block20CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 4 = true :=
  case6Coordinates_of_block 20 0 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 20) 4 4 = true :=
  case6Coordinates_of_block 20 4 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 20) 8 4 = true :=
  case6Coordinates_of_block 20 8 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 20) 12 4 = true :=
  case6Coordinates_of_block 20 12 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 20) 16 4 = true :=
  case6Coordinates_of_block 20 16 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 20) 20 4 = true :=
  case6Coordinates_of_block 20 20 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 20) 24 4 = true :=
  case6Coordinates_of_block 20 24 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 20) 28 4 = true :=
  case6Coordinates_of_block 20 28 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 20) 32 4 = true :=
  case6Coordinates_of_block 20 32 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 20) 36 4 = true :=
  case6Coordinates_of_block 20 36 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 20) 40 4 = true :=
  case6Coordinates_of_block 20 40 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 20) 44 4 = true :=
  case6Coordinates_of_block 20 44 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 20) 48 4 = true :=
  case6Coordinates_of_block 20 48 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 20) 52 4 = true :=
  case6Coordinates_of_block 20 52 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 20) 56 4 = true :=
  case6Coordinates_of_block 20 56 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 20) 60 4 = true :=
  case6Coordinates_of_block 20 60 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 20) 64 4 = true :=
  case6Coordinates_of_block 20 64 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 20) 68 4 = true :=
  case6Coordinates_of_block 20 68 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 20) 72 4 = true :=
  case6Coordinates_of_block 20 72 4 case6Block20FastCheck (by decide)

theorem case6Block20CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 20) 76 1 = true :=
  case6Coordinates_of_block 20 76 1 case6Block20FastCheck (by decide)

theorem case6Block20CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 4 4 case6Block20CoordChunk0 case6Block20CoordChunk1

theorem case6Block20CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 8 4 case6Block20CoordinatesPrefix8 case6Block20CoordChunk2

theorem case6Block20CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 12 4 case6Block20CoordinatesPrefix12 case6Block20CoordChunk3

theorem case6Block20CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 16 4 case6Block20CoordinatesPrefix16 case6Block20CoordChunk4

theorem case6Block20CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 20 4 case6Block20CoordinatesPrefix20 case6Block20CoordChunk5

theorem case6Block20CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 24 4 case6Block20CoordinatesPrefix24 case6Block20CoordChunk6

theorem case6Block20CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 28 4 case6Block20CoordinatesPrefix28 case6Block20CoordChunk7

theorem case6Block20CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 32 4 case6Block20CoordinatesPrefix32 case6Block20CoordChunk8

theorem case6Block20CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 36 4 case6Block20CoordinatesPrefix36 case6Block20CoordChunk9

theorem case6Block20CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 40 4 case6Block20CoordinatesPrefix40 case6Block20CoordChunk10

theorem case6Block20CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 44 4 case6Block20CoordinatesPrefix44 case6Block20CoordChunk11

theorem case6Block20CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 48 4 case6Block20CoordinatesPrefix48 case6Block20CoordChunk12

theorem case6Block20CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 52 4 case6Block20CoordinatesPrefix52 case6Block20CoordChunk13

theorem case6Block20CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 56 4 case6Block20CoordinatesPrefix56 case6Block20CoordChunk14

theorem case6Block20CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 60 4 case6Block20CoordinatesPrefix60 case6Block20CoordChunk15

theorem case6Block20CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 64 4 case6Block20CoordinatesPrefix64 case6Block20CoordChunk16

theorem case6Block20CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 68 4 case6Block20CoordinatesPrefix68 case6Block20CoordChunk17

theorem case6Block20CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 72 4 case6Block20CoordinatesPrefix72 case6Block20CoordChunk18

theorem case6Block20Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 20) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 20) 0 76 1 case6Block20CoordinatesPrefix76 case6Block20CoordChunk19

theorem case6Block20CacheLength :
    (case6LookupBlock case6BlockCache 20).length = 77 := by decide

theorem case6BlockChunk20 : case6RangeCheck case6BlockOk 20 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 20 case6Block20CacheLength case6Block20Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block21FastCheck : case6BlockOk 21 = true :=
  case6FastBlock_sound 21 (by decide +kernel)

theorem case6Block21CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 4 = true :=
  case6Coordinates_of_block 21 0 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 21) 4 4 = true :=
  case6Coordinates_of_block 21 4 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 21) 8 4 = true :=
  case6Coordinates_of_block 21 8 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 21) 12 4 = true :=
  case6Coordinates_of_block 21 12 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 21) 16 4 = true :=
  case6Coordinates_of_block 21 16 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 21) 20 4 = true :=
  case6Coordinates_of_block 21 20 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 21) 24 4 = true :=
  case6Coordinates_of_block 21 24 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 21) 28 4 = true :=
  case6Coordinates_of_block 21 28 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 21) 32 4 = true :=
  case6Coordinates_of_block 21 32 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 21) 36 4 = true :=
  case6Coordinates_of_block 21 36 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 21) 40 4 = true :=
  case6Coordinates_of_block 21 40 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 21) 44 4 = true :=
  case6Coordinates_of_block 21 44 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 21) 48 4 = true :=
  case6Coordinates_of_block 21 48 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 21) 52 4 = true :=
  case6Coordinates_of_block 21 52 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 21) 56 4 = true :=
  case6Coordinates_of_block 21 56 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 21) 60 4 = true :=
  case6Coordinates_of_block 21 60 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 21) 64 4 = true :=
  case6Coordinates_of_block 21 64 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 21) 68 4 = true :=
  case6Coordinates_of_block 21 68 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 21) 72 4 = true :=
  case6Coordinates_of_block 21 72 4 case6Block21FastCheck (by decide)

theorem case6Block21CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 21) 76 1 = true :=
  case6Coordinates_of_block 21 76 1 case6Block21FastCheck (by decide)

theorem case6Block21CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 4 4 case6Block21CoordChunk0 case6Block21CoordChunk1

theorem case6Block21CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 8 4 case6Block21CoordinatesPrefix8 case6Block21CoordChunk2

theorem case6Block21CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 12 4 case6Block21CoordinatesPrefix12 case6Block21CoordChunk3

theorem case6Block21CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 16 4 case6Block21CoordinatesPrefix16 case6Block21CoordChunk4

theorem case6Block21CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 20 4 case6Block21CoordinatesPrefix20 case6Block21CoordChunk5

theorem case6Block21CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 24 4 case6Block21CoordinatesPrefix24 case6Block21CoordChunk6

theorem case6Block21CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 28 4 case6Block21CoordinatesPrefix28 case6Block21CoordChunk7

theorem case6Block21CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 32 4 case6Block21CoordinatesPrefix32 case6Block21CoordChunk8

theorem case6Block21CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 36 4 case6Block21CoordinatesPrefix36 case6Block21CoordChunk9

theorem case6Block21CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 40 4 case6Block21CoordinatesPrefix40 case6Block21CoordChunk10

theorem case6Block21CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 44 4 case6Block21CoordinatesPrefix44 case6Block21CoordChunk11

theorem case6Block21CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 48 4 case6Block21CoordinatesPrefix48 case6Block21CoordChunk12

theorem case6Block21CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 52 4 case6Block21CoordinatesPrefix52 case6Block21CoordChunk13

theorem case6Block21CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 56 4 case6Block21CoordinatesPrefix56 case6Block21CoordChunk14

theorem case6Block21CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 60 4 case6Block21CoordinatesPrefix60 case6Block21CoordChunk15

theorem case6Block21CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 64 4 case6Block21CoordinatesPrefix64 case6Block21CoordChunk16

theorem case6Block21CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 68 4 case6Block21CoordinatesPrefix68 case6Block21CoordChunk17

theorem case6Block21CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 72 4 case6Block21CoordinatesPrefix72 case6Block21CoordChunk18

theorem case6Block21Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 21) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 21) 0 76 1 case6Block21CoordinatesPrefix76 case6Block21CoordChunk19

theorem case6Block21CacheLength :
    (case6LookupBlock case6BlockCache 21).length = 77 := by decide

theorem case6BlockChunk21 : case6RangeCheck case6BlockOk 21 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 21 case6Block21CacheLength case6Block21Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block22FastCheck : case6BlockOk 22 = true :=
  case6FastBlock_sound 22 (by decide +kernel)

theorem case6Block22CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 4 = true :=
  case6Coordinates_of_block 22 0 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 22) 4 4 = true :=
  case6Coordinates_of_block 22 4 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 22) 8 4 = true :=
  case6Coordinates_of_block 22 8 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 22) 12 4 = true :=
  case6Coordinates_of_block 22 12 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 22) 16 4 = true :=
  case6Coordinates_of_block 22 16 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 22) 20 4 = true :=
  case6Coordinates_of_block 22 20 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 22) 24 4 = true :=
  case6Coordinates_of_block 22 24 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 22) 28 4 = true :=
  case6Coordinates_of_block 22 28 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 22) 32 4 = true :=
  case6Coordinates_of_block 22 32 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 22) 36 4 = true :=
  case6Coordinates_of_block 22 36 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 22) 40 4 = true :=
  case6Coordinates_of_block 22 40 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 22) 44 4 = true :=
  case6Coordinates_of_block 22 44 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 22) 48 4 = true :=
  case6Coordinates_of_block 22 48 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 22) 52 4 = true :=
  case6Coordinates_of_block 22 52 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 22) 56 4 = true :=
  case6Coordinates_of_block 22 56 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 22) 60 4 = true :=
  case6Coordinates_of_block 22 60 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 22) 64 4 = true :=
  case6Coordinates_of_block 22 64 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 22) 68 4 = true :=
  case6Coordinates_of_block 22 68 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 22) 72 4 = true :=
  case6Coordinates_of_block 22 72 4 case6Block22FastCheck (by decide)

theorem case6Block22CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 22) 76 1 = true :=
  case6Coordinates_of_block 22 76 1 case6Block22FastCheck (by decide)

theorem case6Block22CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 4 4 case6Block22CoordChunk0 case6Block22CoordChunk1

theorem case6Block22CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 8 4 case6Block22CoordinatesPrefix8 case6Block22CoordChunk2

theorem case6Block22CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 12 4 case6Block22CoordinatesPrefix12 case6Block22CoordChunk3

theorem case6Block22CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 16 4 case6Block22CoordinatesPrefix16 case6Block22CoordChunk4

theorem case6Block22CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 20 4 case6Block22CoordinatesPrefix20 case6Block22CoordChunk5

theorem case6Block22CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 24 4 case6Block22CoordinatesPrefix24 case6Block22CoordChunk6

theorem case6Block22CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 28 4 case6Block22CoordinatesPrefix28 case6Block22CoordChunk7

theorem case6Block22CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 32 4 case6Block22CoordinatesPrefix32 case6Block22CoordChunk8

theorem case6Block22CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 36 4 case6Block22CoordinatesPrefix36 case6Block22CoordChunk9

theorem case6Block22CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 40 4 case6Block22CoordinatesPrefix40 case6Block22CoordChunk10

theorem case6Block22CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 44 4 case6Block22CoordinatesPrefix44 case6Block22CoordChunk11

theorem case6Block22CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 48 4 case6Block22CoordinatesPrefix48 case6Block22CoordChunk12

theorem case6Block22CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 52 4 case6Block22CoordinatesPrefix52 case6Block22CoordChunk13

theorem case6Block22CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 56 4 case6Block22CoordinatesPrefix56 case6Block22CoordChunk14

theorem case6Block22CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 60 4 case6Block22CoordinatesPrefix60 case6Block22CoordChunk15

theorem case6Block22CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 64 4 case6Block22CoordinatesPrefix64 case6Block22CoordChunk16

theorem case6Block22CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 68 4 case6Block22CoordinatesPrefix68 case6Block22CoordChunk17

theorem case6Block22CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 72 4 case6Block22CoordinatesPrefix72 case6Block22CoordChunk18

theorem case6Block22Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 22) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 22) 0 76 1 case6Block22CoordinatesPrefix76 case6Block22CoordChunk19

theorem case6Block22CacheLength :
    (case6LookupBlock case6BlockCache 22).length = 77 := by decide

theorem case6BlockChunk22 : case6RangeCheck case6BlockOk 22 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 22 case6Block22CacheLength case6Block22Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block23FastCheck : case6BlockOk 23 = true :=
  case6FastBlock_sound 23 (by decide +kernel)

theorem case6Block23CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 4 = true :=
  case6Coordinates_of_block 23 0 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 23) 4 4 = true :=
  case6Coordinates_of_block 23 4 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 23) 8 4 = true :=
  case6Coordinates_of_block 23 8 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 23) 12 4 = true :=
  case6Coordinates_of_block 23 12 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 23) 16 4 = true :=
  case6Coordinates_of_block 23 16 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 23) 20 4 = true :=
  case6Coordinates_of_block 23 20 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 23) 24 4 = true :=
  case6Coordinates_of_block 23 24 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 23) 28 4 = true :=
  case6Coordinates_of_block 23 28 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 23) 32 4 = true :=
  case6Coordinates_of_block 23 32 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 23) 36 4 = true :=
  case6Coordinates_of_block 23 36 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 23) 40 4 = true :=
  case6Coordinates_of_block 23 40 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 23) 44 4 = true :=
  case6Coordinates_of_block 23 44 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 23) 48 4 = true :=
  case6Coordinates_of_block 23 48 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 23) 52 4 = true :=
  case6Coordinates_of_block 23 52 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 23) 56 4 = true :=
  case6Coordinates_of_block 23 56 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 23) 60 4 = true :=
  case6Coordinates_of_block 23 60 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 23) 64 4 = true :=
  case6Coordinates_of_block 23 64 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 23) 68 4 = true :=
  case6Coordinates_of_block 23 68 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 23) 72 4 = true :=
  case6Coordinates_of_block 23 72 4 case6Block23FastCheck (by decide)

theorem case6Block23CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 23) 76 1 = true :=
  case6Coordinates_of_block 23 76 1 case6Block23FastCheck (by decide)

theorem case6Block23CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 4 4 case6Block23CoordChunk0 case6Block23CoordChunk1

theorem case6Block23CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 8 4 case6Block23CoordinatesPrefix8 case6Block23CoordChunk2

theorem case6Block23CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 12 4 case6Block23CoordinatesPrefix12 case6Block23CoordChunk3

theorem case6Block23CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 16 4 case6Block23CoordinatesPrefix16 case6Block23CoordChunk4

theorem case6Block23CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 20 4 case6Block23CoordinatesPrefix20 case6Block23CoordChunk5

theorem case6Block23CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 24 4 case6Block23CoordinatesPrefix24 case6Block23CoordChunk6

theorem case6Block23CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 28 4 case6Block23CoordinatesPrefix28 case6Block23CoordChunk7

theorem case6Block23CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 32 4 case6Block23CoordinatesPrefix32 case6Block23CoordChunk8

theorem case6Block23CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 36 4 case6Block23CoordinatesPrefix36 case6Block23CoordChunk9

theorem case6Block23CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 40 4 case6Block23CoordinatesPrefix40 case6Block23CoordChunk10

theorem case6Block23CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 44 4 case6Block23CoordinatesPrefix44 case6Block23CoordChunk11

theorem case6Block23CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 48 4 case6Block23CoordinatesPrefix48 case6Block23CoordChunk12

theorem case6Block23CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 52 4 case6Block23CoordinatesPrefix52 case6Block23CoordChunk13

theorem case6Block23CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 56 4 case6Block23CoordinatesPrefix56 case6Block23CoordChunk14

theorem case6Block23CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 60 4 case6Block23CoordinatesPrefix60 case6Block23CoordChunk15

theorem case6Block23CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 64 4 case6Block23CoordinatesPrefix64 case6Block23CoordChunk16

theorem case6Block23CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 68 4 case6Block23CoordinatesPrefix68 case6Block23CoordChunk17

theorem case6Block23CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 72 4 case6Block23CoordinatesPrefix72 case6Block23CoordChunk18

theorem case6Block23Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 23) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 23) 0 76 1 case6Block23CoordinatesPrefix76 case6Block23CoordChunk19

theorem case6Block23CacheLength :
    (case6LookupBlock case6BlockCache 23).length = 77 := by decide

theorem case6BlockChunk23 : case6RangeCheck case6BlockOk 23 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 23 case6Block23CacheLength case6Block23Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block24FastCheck : case6BlockOk 24 = true :=
  case6FastBlock_sound 24 (by decide +kernel)

theorem case6Block24CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 4 = true :=
  case6Coordinates_of_block 24 0 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 24) 4 4 = true :=
  case6Coordinates_of_block 24 4 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 24) 8 4 = true :=
  case6Coordinates_of_block 24 8 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 24) 12 4 = true :=
  case6Coordinates_of_block 24 12 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 24) 16 4 = true :=
  case6Coordinates_of_block 24 16 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 24) 20 4 = true :=
  case6Coordinates_of_block 24 20 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 24) 24 4 = true :=
  case6Coordinates_of_block 24 24 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 24) 28 4 = true :=
  case6Coordinates_of_block 24 28 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 24) 32 4 = true :=
  case6Coordinates_of_block 24 32 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 24) 36 4 = true :=
  case6Coordinates_of_block 24 36 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 24) 40 4 = true :=
  case6Coordinates_of_block 24 40 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 24) 44 4 = true :=
  case6Coordinates_of_block 24 44 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 24) 48 4 = true :=
  case6Coordinates_of_block 24 48 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 24) 52 4 = true :=
  case6Coordinates_of_block 24 52 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 24) 56 4 = true :=
  case6Coordinates_of_block 24 56 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 24) 60 4 = true :=
  case6Coordinates_of_block 24 60 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 24) 64 4 = true :=
  case6Coordinates_of_block 24 64 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 24) 68 4 = true :=
  case6Coordinates_of_block 24 68 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 24) 72 4 = true :=
  case6Coordinates_of_block 24 72 4 case6Block24FastCheck (by decide)

theorem case6Block24CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 24) 76 1 = true :=
  case6Coordinates_of_block 24 76 1 case6Block24FastCheck (by decide)

theorem case6Block24CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 4 4 case6Block24CoordChunk0 case6Block24CoordChunk1

theorem case6Block24CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 8 4 case6Block24CoordinatesPrefix8 case6Block24CoordChunk2

theorem case6Block24CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 12 4 case6Block24CoordinatesPrefix12 case6Block24CoordChunk3

theorem case6Block24CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 16 4 case6Block24CoordinatesPrefix16 case6Block24CoordChunk4

theorem case6Block24CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 20 4 case6Block24CoordinatesPrefix20 case6Block24CoordChunk5

theorem case6Block24CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 24 4 case6Block24CoordinatesPrefix24 case6Block24CoordChunk6

theorem case6Block24CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 28 4 case6Block24CoordinatesPrefix28 case6Block24CoordChunk7

theorem case6Block24CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 32 4 case6Block24CoordinatesPrefix32 case6Block24CoordChunk8

theorem case6Block24CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 36 4 case6Block24CoordinatesPrefix36 case6Block24CoordChunk9

theorem case6Block24CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 40 4 case6Block24CoordinatesPrefix40 case6Block24CoordChunk10

theorem case6Block24CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 44 4 case6Block24CoordinatesPrefix44 case6Block24CoordChunk11

theorem case6Block24CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 48 4 case6Block24CoordinatesPrefix48 case6Block24CoordChunk12

theorem case6Block24CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 52 4 case6Block24CoordinatesPrefix52 case6Block24CoordChunk13

theorem case6Block24CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 56 4 case6Block24CoordinatesPrefix56 case6Block24CoordChunk14

theorem case6Block24CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 60 4 case6Block24CoordinatesPrefix60 case6Block24CoordChunk15

theorem case6Block24CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 64 4 case6Block24CoordinatesPrefix64 case6Block24CoordChunk16

theorem case6Block24CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 68 4 case6Block24CoordinatesPrefix68 case6Block24CoordChunk17

theorem case6Block24CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 72 4 case6Block24CoordinatesPrefix72 case6Block24CoordChunk18

theorem case6Block24Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 24) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 24) 0 76 1 case6Block24CoordinatesPrefix76 case6Block24CoordChunk19

theorem case6Block24CacheLength :
    (case6LookupBlock case6BlockCache 24).length = 77 := by decide

theorem case6BlockChunk24 : case6RangeCheck case6BlockOk 24 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 24 case6Block24CacheLength case6Block24Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block25FastCheck : case6BlockOk 25 = true :=
  case6FastBlock_sound 25 (by decide +kernel)

theorem case6Block25CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 4 = true :=
  case6Coordinates_of_block 25 0 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 25) 4 4 = true :=
  case6Coordinates_of_block 25 4 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 25) 8 4 = true :=
  case6Coordinates_of_block 25 8 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 25) 12 4 = true :=
  case6Coordinates_of_block 25 12 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 25) 16 4 = true :=
  case6Coordinates_of_block 25 16 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 25) 20 4 = true :=
  case6Coordinates_of_block 25 20 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 25) 24 4 = true :=
  case6Coordinates_of_block 25 24 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 25) 28 4 = true :=
  case6Coordinates_of_block 25 28 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 25) 32 4 = true :=
  case6Coordinates_of_block 25 32 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 25) 36 4 = true :=
  case6Coordinates_of_block 25 36 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 25) 40 4 = true :=
  case6Coordinates_of_block 25 40 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 25) 44 4 = true :=
  case6Coordinates_of_block 25 44 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 25) 48 4 = true :=
  case6Coordinates_of_block 25 48 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 25) 52 4 = true :=
  case6Coordinates_of_block 25 52 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 25) 56 4 = true :=
  case6Coordinates_of_block 25 56 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 25) 60 4 = true :=
  case6Coordinates_of_block 25 60 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 25) 64 4 = true :=
  case6Coordinates_of_block 25 64 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 25) 68 4 = true :=
  case6Coordinates_of_block 25 68 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 25) 72 4 = true :=
  case6Coordinates_of_block 25 72 4 case6Block25FastCheck (by decide)

theorem case6Block25CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 25) 76 1 = true :=
  case6Coordinates_of_block 25 76 1 case6Block25FastCheck (by decide)

theorem case6Block25CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 4 4 case6Block25CoordChunk0 case6Block25CoordChunk1

theorem case6Block25CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 8 4 case6Block25CoordinatesPrefix8 case6Block25CoordChunk2

theorem case6Block25CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 12 4 case6Block25CoordinatesPrefix12 case6Block25CoordChunk3

theorem case6Block25CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 16 4 case6Block25CoordinatesPrefix16 case6Block25CoordChunk4

theorem case6Block25CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 20 4 case6Block25CoordinatesPrefix20 case6Block25CoordChunk5

theorem case6Block25CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 24 4 case6Block25CoordinatesPrefix24 case6Block25CoordChunk6

theorem case6Block25CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 28 4 case6Block25CoordinatesPrefix28 case6Block25CoordChunk7

theorem case6Block25CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 32 4 case6Block25CoordinatesPrefix32 case6Block25CoordChunk8

theorem case6Block25CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 36 4 case6Block25CoordinatesPrefix36 case6Block25CoordChunk9

theorem case6Block25CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 40 4 case6Block25CoordinatesPrefix40 case6Block25CoordChunk10

theorem case6Block25CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 44 4 case6Block25CoordinatesPrefix44 case6Block25CoordChunk11

theorem case6Block25CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 48 4 case6Block25CoordinatesPrefix48 case6Block25CoordChunk12

theorem case6Block25CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 52 4 case6Block25CoordinatesPrefix52 case6Block25CoordChunk13

theorem case6Block25CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 56 4 case6Block25CoordinatesPrefix56 case6Block25CoordChunk14

theorem case6Block25CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 60 4 case6Block25CoordinatesPrefix60 case6Block25CoordChunk15

theorem case6Block25CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 64 4 case6Block25CoordinatesPrefix64 case6Block25CoordChunk16

theorem case6Block25CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 68 4 case6Block25CoordinatesPrefix68 case6Block25CoordChunk17

theorem case6Block25CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 72 4 case6Block25CoordinatesPrefix72 case6Block25CoordChunk18

theorem case6Block25Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 25) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 25) 0 76 1 case6Block25CoordinatesPrefix76 case6Block25CoordChunk19

theorem case6Block25CacheLength :
    (case6LookupBlock case6BlockCache 25).length = 77 := by decide

theorem case6BlockChunk25 : case6RangeCheck case6BlockOk 25 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 25 case6Block25CacheLength case6Block25Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block26FastCheck : case6BlockOk 26 = true :=
  case6FastBlock_sound 26 (by decide +kernel)

theorem case6Block26CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 4 = true :=
  case6Coordinates_of_block 26 0 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 26) 4 4 = true :=
  case6Coordinates_of_block 26 4 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 26) 8 4 = true :=
  case6Coordinates_of_block 26 8 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 26) 12 4 = true :=
  case6Coordinates_of_block 26 12 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 26) 16 4 = true :=
  case6Coordinates_of_block 26 16 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 26) 20 4 = true :=
  case6Coordinates_of_block 26 20 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 26) 24 4 = true :=
  case6Coordinates_of_block 26 24 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 26) 28 4 = true :=
  case6Coordinates_of_block 26 28 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 26) 32 4 = true :=
  case6Coordinates_of_block 26 32 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 26) 36 4 = true :=
  case6Coordinates_of_block 26 36 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 26) 40 4 = true :=
  case6Coordinates_of_block 26 40 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 26) 44 4 = true :=
  case6Coordinates_of_block 26 44 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 26) 48 4 = true :=
  case6Coordinates_of_block 26 48 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 26) 52 4 = true :=
  case6Coordinates_of_block 26 52 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 26) 56 4 = true :=
  case6Coordinates_of_block 26 56 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 26) 60 4 = true :=
  case6Coordinates_of_block 26 60 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 26) 64 4 = true :=
  case6Coordinates_of_block 26 64 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 26) 68 4 = true :=
  case6Coordinates_of_block 26 68 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 26) 72 4 = true :=
  case6Coordinates_of_block 26 72 4 case6Block26FastCheck (by decide)

theorem case6Block26CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 26) 76 1 = true :=
  case6Coordinates_of_block 26 76 1 case6Block26FastCheck (by decide)

theorem case6Block26CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 4 4 case6Block26CoordChunk0 case6Block26CoordChunk1

theorem case6Block26CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 8 4 case6Block26CoordinatesPrefix8 case6Block26CoordChunk2

theorem case6Block26CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 12 4 case6Block26CoordinatesPrefix12 case6Block26CoordChunk3

theorem case6Block26CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 16 4 case6Block26CoordinatesPrefix16 case6Block26CoordChunk4

theorem case6Block26CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 20 4 case6Block26CoordinatesPrefix20 case6Block26CoordChunk5

theorem case6Block26CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 24 4 case6Block26CoordinatesPrefix24 case6Block26CoordChunk6

theorem case6Block26CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 28 4 case6Block26CoordinatesPrefix28 case6Block26CoordChunk7

theorem case6Block26CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 32 4 case6Block26CoordinatesPrefix32 case6Block26CoordChunk8

theorem case6Block26CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 36 4 case6Block26CoordinatesPrefix36 case6Block26CoordChunk9

theorem case6Block26CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 40 4 case6Block26CoordinatesPrefix40 case6Block26CoordChunk10

theorem case6Block26CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 44 4 case6Block26CoordinatesPrefix44 case6Block26CoordChunk11

theorem case6Block26CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 48 4 case6Block26CoordinatesPrefix48 case6Block26CoordChunk12

theorem case6Block26CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 52 4 case6Block26CoordinatesPrefix52 case6Block26CoordChunk13

theorem case6Block26CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 56 4 case6Block26CoordinatesPrefix56 case6Block26CoordChunk14

theorem case6Block26CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 60 4 case6Block26CoordinatesPrefix60 case6Block26CoordChunk15

theorem case6Block26CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 64 4 case6Block26CoordinatesPrefix64 case6Block26CoordChunk16

theorem case6Block26CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 68 4 case6Block26CoordinatesPrefix68 case6Block26CoordChunk17

theorem case6Block26CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 72 4 case6Block26CoordinatesPrefix72 case6Block26CoordChunk18

theorem case6Block26Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 26) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 26) 0 76 1 case6Block26CoordinatesPrefix76 case6Block26CoordChunk19

theorem case6Block26CacheLength :
    (case6LookupBlock case6BlockCache 26).length = 77 := by decide

theorem case6BlockChunk26 : case6RangeCheck case6BlockOk 26 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 26 case6Block26CacheLength case6Block26Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block27FastCheck : case6BlockOk 27 = true :=
  case6FastBlock_sound 27 (by decide +kernel)

theorem case6Block27CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 4 = true :=
  case6Coordinates_of_block 27 0 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 27) 4 4 = true :=
  case6Coordinates_of_block 27 4 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 27) 8 4 = true :=
  case6Coordinates_of_block 27 8 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 27) 12 4 = true :=
  case6Coordinates_of_block 27 12 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 27) 16 4 = true :=
  case6Coordinates_of_block 27 16 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 27) 20 4 = true :=
  case6Coordinates_of_block 27 20 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 27) 24 4 = true :=
  case6Coordinates_of_block 27 24 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 27) 28 4 = true :=
  case6Coordinates_of_block 27 28 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 27) 32 4 = true :=
  case6Coordinates_of_block 27 32 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 27) 36 4 = true :=
  case6Coordinates_of_block 27 36 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 27) 40 4 = true :=
  case6Coordinates_of_block 27 40 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 27) 44 4 = true :=
  case6Coordinates_of_block 27 44 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 27) 48 4 = true :=
  case6Coordinates_of_block 27 48 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 27) 52 4 = true :=
  case6Coordinates_of_block 27 52 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 27) 56 4 = true :=
  case6Coordinates_of_block 27 56 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 27) 60 4 = true :=
  case6Coordinates_of_block 27 60 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 27) 64 4 = true :=
  case6Coordinates_of_block 27 64 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 27) 68 4 = true :=
  case6Coordinates_of_block 27 68 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 27) 72 4 = true :=
  case6Coordinates_of_block 27 72 4 case6Block27FastCheck (by decide)

theorem case6Block27CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 27) 76 1 = true :=
  case6Coordinates_of_block 27 76 1 case6Block27FastCheck (by decide)

theorem case6Block27CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 4 4 case6Block27CoordChunk0 case6Block27CoordChunk1

theorem case6Block27CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 8 4 case6Block27CoordinatesPrefix8 case6Block27CoordChunk2

theorem case6Block27CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 12 4 case6Block27CoordinatesPrefix12 case6Block27CoordChunk3

theorem case6Block27CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 16 4 case6Block27CoordinatesPrefix16 case6Block27CoordChunk4

theorem case6Block27CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 20 4 case6Block27CoordinatesPrefix20 case6Block27CoordChunk5

theorem case6Block27CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 24 4 case6Block27CoordinatesPrefix24 case6Block27CoordChunk6

theorem case6Block27CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 28 4 case6Block27CoordinatesPrefix28 case6Block27CoordChunk7

theorem case6Block27CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 32 4 case6Block27CoordinatesPrefix32 case6Block27CoordChunk8

theorem case6Block27CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 36 4 case6Block27CoordinatesPrefix36 case6Block27CoordChunk9

theorem case6Block27CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 40 4 case6Block27CoordinatesPrefix40 case6Block27CoordChunk10

theorem case6Block27CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 44 4 case6Block27CoordinatesPrefix44 case6Block27CoordChunk11

theorem case6Block27CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 48 4 case6Block27CoordinatesPrefix48 case6Block27CoordChunk12

theorem case6Block27CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 52 4 case6Block27CoordinatesPrefix52 case6Block27CoordChunk13

theorem case6Block27CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 56 4 case6Block27CoordinatesPrefix56 case6Block27CoordChunk14

theorem case6Block27CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 60 4 case6Block27CoordinatesPrefix60 case6Block27CoordChunk15

theorem case6Block27CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 64 4 case6Block27CoordinatesPrefix64 case6Block27CoordChunk16

theorem case6Block27CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 68 4 case6Block27CoordinatesPrefix68 case6Block27CoordChunk17

theorem case6Block27CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 72 4 case6Block27CoordinatesPrefix72 case6Block27CoordChunk18

theorem case6Block27Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 27) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 27) 0 76 1 case6Block27CoordinatesPrefix76 case6Block27CoordChunk19

theorem case6Block27CacheLength :
    (case6LookupBlock case6BlockCache 27).length = 77 := by decide

theorem case6BlockChunk27 : case6RangeCheck case6BlockOk 27 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 27 case6Block27CacheLength case6Block27Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block28FastCheck : case6BlockOk 28 = true :=
  case6FastBlock_sound 28 (by decide +kernel)

theorem case6Block28CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 4 = true :=
  case6Coordinates_of_block 28 0 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 28) 4 4 = true :=
  case6Coordinates_of_block 28 4 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 28) 8 4 = true :=
  case6Coordinates_of_block 28 8 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 28) 12 4 = true :=
  case6Coordinates_of_block 28 12 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 28) 16 4 = true :=
  case6Coordinates_of_block 28 16 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 28) 20 4 = true :=
  case6Coordinates_of_block 28 20 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 28) 24 4 = true :=
  case6Coordinates_of_block 28 24 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 28) 28 4 = true :=
  case6Coordinates_of_block 28 28 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 28) 32 4 = true :=
  case6Coordinates_of_block 28 32 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 28) 36 4 = true :=
  case6Coordinates_of_block 28 36 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 28) 40 4 = true :=
  case6Coordinates_of_block 28 40 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 28) 44 4 = true :=
  case6Coordinates_of_block 28 44 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 28) 48 4 = true :=
  case6Coordinates_of_block 28 48 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 28) 52 4 = true :=
  case6Coordinates_of_block 28 52 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 28) 56 4 = true :=
  case6Coordinates_of_block 28 56 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 28) 60 4 = true :=
  case6Coordinates_of_block 28 60 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 28) 64 4 = true :=
  case6Coordinates_of_block 28 64 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 28) 68 4 = true :=
  case6Coordinates_of_block 28 68 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 28) 72 4 = true :=
  case6Coordinates_of_block 28 72 4 case6Block28FastCheck (by decide)

theorem case6Block28CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 28) 76 1 = true :=
  case6Coordinates_of_block 28 76 1 case6Block28FastCheck (by decide)

theorem case6Block28CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 4 4 case6Block28CoordChunk0 case6Block28CoordChunk1

theorem case6Block28CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 8 4 case6Block28CoordinatesPrefix8 case6Block28CoordChunk2

theorem case6Block28CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 12 4 case6Block28CoordinatesPrefix12 case6Block28CoordChunk3

theorem case6Block28CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 16 4 case6Block28CoordinatesPrefix16 case6Block28CoordChunk4

theorem case6Block28CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 20 4 case6Block28CoordinatesPrefix20 case6Block28CoordChunk5

theorem case6Block28CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 24 4 case6Block28CoordinatesPrefix24 case6Block28CoordChunk6

theorem case6Block28CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 28 4 case6Block28CoordinatesPrefix28 case6Block28CoordChunk7

theorem case6Block28CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 32 4 case6Block28CoordinatesPrefix32 case6Block28CoordChunk8

theorem case6Block28CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 36 4 case6Block28CoordinatesPrefix36 case6Block28CoordChunk9

theorem case6Block28CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 40 4 case6Block28CoordinatesPrefix40 case6Block28CoordChunk10

theorem case6Block28CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 44 4 case6Block28CoordinatesPrefix44 case6Block28CoordChunk11

theorem case6Block28CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 48 4 case6Block28CoordinatesPrefix48 case6Block28CoordChunk12

theorem case6Block28CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 52 4 case6Block28CoordinatesPrefix52 case6Block28CoordChunk13

theorem case6Block28CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 56 4 case6Block28CoordinatesPrefix56 case6Block28CoordChunk14

theorem case6Block28CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 60 4 case6Block28CoordinatesPrefix60 case6Block28CoordChunk15

theorem case6Block28CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 64 4 case6Block28CoordinatesPrefix64 case6Block28CoordChunk16

theorem case6Block28CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 68 4 case6Block28CoordinatesPrefix68 case6Block28CoordChunk17

theorem case6Block28CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 72 4 case6Block28CoordinatesPrefix72 case6Block28CoordChunk18

theorem case6Block28Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 28) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 28) 0 76 1 case6Block28CoordinatesPrefix76 case6Block28CoordChunk19

theorem case6Block28CacheLength :
    (case6LookupBlock case6BlockCache 28).length = 77 := by decide

theorem case6BlockChunk28 : case6RangeCheck case6BlockOk 28 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 28 case6Block28CacheLength case6Block28Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block29FastCheck : case6BlockOk 29 = true :=
  case6FastBlock_sound 29 (by decide +kernel)

theorem case6Block29CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 4 = true :=
  case6Coordinates_of_block 29 0 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 29) 4 4 = true :=
  case6Coordinates_of_block 29 4 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 29) 8 4 = true :=
  case6Coordinates_of_block 29 8 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 29) 12 4 = true :=
  case6Coordinates_of_block 29 12 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 29) 16 4 = true :=
  case6Coordinates_of_block 29 16 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 29) 20 4 = true :=
  case6Coordinates_of_block 29 20 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 29) 24 4 = true :=
  case6Coordinates_of_block 29 24 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 29) 28 4 = true :=
  case6Coordinates_of_block 29 28 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 29) 32 4 = true :=
  case6Coordinates_of_block 29 32 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 29) 36 4 = true :=
  case6Coordinates_of_block 29 36 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 29) 40 4 = true :=
  case6Coordinates_of_block 29 40 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 29) 44 4 = true :=
  case6Coordinates_of_block 29 44 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 29) 48 4 = true :=
  case6Coordinates_of_block 29 48 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 29) 52 4 = true :=
  case6Coordinates_of_block 29 52 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 29) 56 4 = true :=
  case6Coordinates_of_block 29 56 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 29) 60 4 = true :=
  case6Coordinates_of_block 29 60 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 29) 64 4 = true :=
  case6Coordinates_of_block 29 64 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 29) 68 4 = true :=
  case6Coordinates_of_block 29 68 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 29) 72 4 = true :=
  case6Coordinates_of_block 29 72 4 case6Block29FastCheck (by decide)

theorem case6Block29CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 29) 76 1 = true :=
  case6Coordinates_of_block 29 76 1 case6Block29FastCheck (by decide)

theorem case6Block29CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 4 4 case6Block29CoordChunk0 case6Block29CoordChunk1

theorem case6Block29CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 8 4 case6Block29CoordinatesPrefix8 case6Block29CoordChunk2

theorem case6Block29CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 12 4 case6Block29CoordinatesPrefix12 case6Block29CoordChunk3

theorem case6Block29CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 16 4 case6Block29CoordinatesPrefix16 case6Block29CoordChunk4

theorem case6Block29CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 20 4 case6Block29CoordinatesPrefix20 case6Block29CoordChunk5

theorem case6Block29CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 24 4 case6Block29CoordinatesPrefix24 case6Block29CoordChunk6

theorem case6Block29CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 28 4 case6Block29CoordinatesPrefix28 case6Block29CoordChunk7

theorem case6Block29CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 32 4 case6Block29CoordinatesPrefix32 case6Block29CoordChunk8

theorem case6Block29CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 36 4 case6Block29CoordinatesPrefix36 case6Block29CoordChunk9

theorem case6Block29CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 40 4 case6Block29CoordinatesPrefix40 case6Block29CoordChunk10

theorem case6Block29CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 44 4 case6Block29CoordinatesPrefix44 case6Block29CoordChunk11

theorem case6Block29CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 48 4 case6Block29CoordinatesPrefix48 case6Block29CoordChunk12

theorem case6Block29CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 52 4 case6Block29CoordinatesPrefix52 case6Block29CoordChunk13

theorem case6Block29CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 56 4 case6Block29CoordinatesPrefix56 case6Block29CoordChunk14

theorem case6Block29CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 60 4 case6Block29CoordinatesPrefix60 case6Block29CoordChunk15

theorem case6Block29CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 64 4 case6Block29CoordinatesPrefix64 case6Block29CoordChunk16

theorem case6Block29CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 68 4 case6Block29CoordinatesPrefix68 case6Block29CoordChunk17

theorem case6Block29CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 72 4 case6Block29CoordinatesPrefix72 case6Block29CoordChunk18

theorem case6Block29Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 29) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 29) 0 76 1 case6Block29CoordinatesPrefix76 case6Block29CoordChunk19

theorem case6Block29CacheLength :
    (case6LookupBlock case6BlockCache 29).length = 77 := by decide

theorem case6BlockChunk29 : case6RangeCheck case6BlockOk 29 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 29 case6Block29CacheLength case6Block29Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block30FastCheck : case6BlockOk 30 = true :=
  case6FastBlock_sound 30 (by decide +kernel)

theorem case6Block30CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 4 = true :=
  case6Coordinates_of_block 30 0 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 30) 4 4 = true :=
  case6Coordinates_of_block 30 4 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 30) 8 4 = true :=
  case6Coordinates_of_block 30 8 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 30) 12 4 = true :=
  case6Coordinates_of_block 30 12 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 30) 16 4 = true :=
  case6Coordinates_of_block 30 16 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 30) 20 4 = true :=
  case6Coordinates_of_block 30 20 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 30) 24 4 = true :=
  case6Coordinates_of_block 30 24 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 30) 28 4 = true :=
  case6Coordinates_of_block 30 28 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 30) 32 4 = true :=
  case6Coordinates_of_block 30 32 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 30) 36 4 = true :=
  case6Coordinates_of_block 30 36 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 30) 40 4 = true :=
  case6Coordinates_of_block 30 40 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 30) 44 4 = true :=
  case6Coordinates_of_block 30 44 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 30) 48 4 = true :=
  case6Coordinates_of_block 30 48 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 30) 52 4 = true :=
  case6Coordinates_of_block 30 52 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 30) 56 4 = true :=
  case6Coordinates_of_block 30 56 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 30) 60 4 = true :=
  case6Coordinates_of_block 30 60 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 30) 64 4 = true :=
  case6Coordinates_of_block 30 64 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 30) 68 4 = true :=
  case6Coordinates_of_block 30 68 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 30) 72 4 = true :=
  case6Coordinates_of_block 30 72 4 case6Block30FastCheck (by decide)

theorem case6Block30CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 30) 76 1 = true :=
  case6Coordinates_of_block 30 76 1 case6Block30FastCheck (by decide)

theorem case6Block30CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 4 4 case6Block30CoordChunk0 case6Block30CoordChunk1

theorem case6Block30CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 8 4 case6Block30CoordinatesPrefix8 case6Block30CoordChunk2

theorem case6Block30CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 12 4 case6Block30CoordinatesPrefix12 case6Block30CoordChunk3

theorem case6Block30CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 16 4 case6Block30CoordinatesPrefix16 case6Block30CoordChunk4

theorem case6Block30CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 20 4 case6Block30CoordinatesPrefix20 case6Block30CoordChunk5

theorem case6Block30CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 24 4 case6Block30CoordinatesPrefix24 case6Block30CoordChunk6

theorem case6Block30CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 28 4 case6Block30CoordinatesPrefix28 case6Block30CoordChunk7

theorem case6Block30CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 32 4 case6Block30CoordinatesPrefix32 case6Block30CoordChunk8

theorem case6Block30CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 36 4 case6Block30CoordinatesPrefix36 case6Block30CoordChunk9

theorem case6Block30CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 40 4 case6Block30CoordinatesPrefix40 case6Block30CoordChunk10

theorem case6Block30CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 44 4 case6Block30CoordinatesPrefix44 case6Block30CoordChunk11

theorem case6Block30CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 48 4 case6Block30CoordinatesPrefix48 case6Block30CoordChunk12

theorem case6Block30CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 52 4 case6Block30CoordinatesPrefix52 case6Block30CoordChunk13

theorem case6Block30CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 56 4 case6Block30CoordinatesPrefix56 case6Block30CoordChunk14

theorem case6Block30CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 60 4 case6Block30CoordinatesPrefix60 case6Block30CoordChunk15

theorem case6Block30CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 64 4 case6Block30CoordinatesPrefix64 case6Block30CoordChunk16

theorem case6Block30CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 68 4 case6Block30CoordinatesPrefix68 case6Block30CoordChunk17

theorem case6Block30CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 72 4 case6Block30CoordinatesPrefix72 case6Block30CoordChunk18

theorem case6Block30Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 30) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 30) 0 76 1 case6Block30CoordinatesPrefix76 case6Block30CoordChunk19

theorem case6Block30CacheLength :
    (case6LookupBlock case6BlockCache 30).length = 77 := by decide

theorem case6BlockChunk30 : case6RangeCheck case6BlockOk 30 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 30 case6Block30CacheLength case6Block30Coordinates)

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


private theorem case6Block31FastCheck : case6BlockOk 31 = true :=
  case6FastBlock_sound 31 (by decide +kernel)

theorem case6Block31CoordChunk0 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 4 = true :=
  case6Coordinates_of_block 31 0 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk1 :
    case6RangeCheck (case6BlockCoordinateOK 31) 4 4 = true :=
  case6Coordinates_of_block 31 4 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk2 :
    case6RangeCheck (case6BlockCoordinateOK 31) 8 4 = true :=
  case6Coordinates_of_block 31 8 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk3 :
    case6RangeCheck (case6BlockCoordinateOK 31) 12 4 = true :=
  case6Coordinates_of_block 31 12 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk4 :
    case6RangeCheck (case6BlockCoordinateOK 31) 16 4 = true :=
  case6Coordinates_of_block 31 16 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk5 :
    case6RangeCheck (case6BlockCoordinateOK 31) 20 4 = true :=
  case6Coordinates_of_block 31 20 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk6 :
    case6RangeCheck (case6BlockCoordinateOK 31) 24 4 = true :=
  case6Coordinates_of_block 31 24 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk7 :
    case6RangeCheck (case6BlockCoordinateOK 31) 28 4 = true :=
  case6Coordinates_of_block 31 28 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk8 :
    case6RangeCheck (case6BlockCoordinateOK 31) 32 4 = true :=
  case6Coordinates_of_block 31 32 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk9 :
    case6RangeCheck (case6BlockCoordinateOK 31) 36 4 = true :=
  case6Coordinates_of_block 31 36 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk10 :
    case6RangeCheck (case6BlockCoordinateOK 31) 40 4 = true :=
  case6Coordinates_of_block 31 40 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk11 :
    case6RangeCheck (case6BlockCoordinateOK 31) 44 4 = true :=
  case6Coordinates_of_block 31 44 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk12 :
    case6RangeCheck (case6BlockCoordinateOK 31) 48 4 = true :=
  case6Coordinates_of_block 31 48 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk13 :
    case6RangeCheck (case6BlockCoordinateOK 31) 52 4 = true :=
  case6Coordinates_of_block 31 52 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk14 :
    case6RangeCheck (case6BlockCoordinateOK 31) 56 4 = true :=
  case6Coordinates_of_block 31 56 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk15 :
    case6RangeCheck (case6BlockCoordinateOK 31) 60 4 = true :=
  case6Coordinates_of_block 31 60 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk16 :
    case6RangeCheck (case6BlockCoordinateOK 31) 64 4 = true :=
  case6Coordinates_of_block 31 64 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk17 :
    case6RangeCheck (case6BlockCoordinateOK 31) 68 4 = true :=
  case6Coordinates_of_block 31 68 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk18 :
    case6RangeCheck (case6BlockCoordinateOK 31) 72 4 = true :=
  case6Coordinates_of_block 31 72 4 case6Block31FastCheck (by decide)

theorem case6Block31CoordChunk19 :
    case6RangeCheck (case6BlockCoordinateOK 31) 76 1 = true :=
  case6Coordinates_of_block 31 76 1 case6Block31FastCheck (by decide)

theorem case6Block31CoordinatesPrefix8 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 8 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 4 4 case6Block31CoordChunk0 case6Block31CoordChunk1

theorem case6Block31CoordinatesPrefix12 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 12 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 8 4 case6Block31CoordinatesPrefix8 case6Block31CoordChunk2

theorem case6Block31CoordinatesPrefix16 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 16 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 12 4 case6Block31CoordinatesPrefix12 case6Block31CoordChunk3

theorem case6Block31CoordinatesPrefix20 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 20 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 16 4 case6Block31CoordinatesPrefix16 case6Block31CoordChunk4

theorem case6Block31CoordinatesPrefix24 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 24 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 20 4 case6Block31CoordinatesPrefix20 case6Block31CoordChunk5

theorem case6Block31CoordinatesPrefix28 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 28 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 24 4 case6Block31CoordinatesPrefix24 case6Block31CoordChunk6

theorem case6Block31CoordinatesPrefix32 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 32 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 28 4 case6Block31CoordinatesPrefix28 case6Block31CoordChunk7

theorem case6Block31CoordinatesPrefix36 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 36 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 32 4 case6Block31CoordinatesPrefix32 case6Block31CoordChunk8

theorem case6Block31CoordinatesPrefix40 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 40 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 36 4 case6Block31CoordinatesPrefix36 case6Block31CoordChunk9

theorem case6Block31CoordinatesPrefix44 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 44 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 40 4 case6Block31CoordinatesPrefix40 case6Block31CoordChunk10

theorem case6Block31CoordinatesPrefix48 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 48 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 44 4 case6Block31CoordinatesPrefix44 case6Block31CoordChunk11

theorem case6Block31CoordinatesPrefix52 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 52 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 48 4 case6Block31CoordinatesPrefix48 case6Block31CoordChunk12

theorem case6Block31CoordinatesPrefix56 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 56 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 52 4 case6Block31CoordinatesPrefix52 case6Block31CoordChunk13

theorem case6Block31CoordinatesPrefix60 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 60 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 56 4 case6Block31CoordinatesPrefix56 case6Block31CoordChunk14

theorem case6Block31CoordinatesPrefix64 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 64 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 60 4 case6Block31CoordinatesPrefix60 case6Block31CoordChunk15

theorem case6Block31CoordinatesPrefix68 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 68 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 64 4 case6Block31CoordinatesPrefix64 case6Block31CoordChunk16

theorem case6Block31CoordinatesPrefix72 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 72 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 68 4 case6Block31CoordinatesPrefix68 case6Block31CoordChunk17

theorem case6Block31CoordinatesPrefix76 :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 76 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 72 4 case6Block31CoordinatesPrefix72 case6Block31CoordChunk18

theorem case6Block31Coordinates :
    case6RangeCheck (case6BlockCoordinateOK 31) 0 77 = true :=
  case6RangeCheck_join (case6BlockCoordinateOK 31) 0 76 1 case6Block31CoordinatesPrefix76 case6Block31CoordChunk19

theorem case6Block31CacheLength :
    (case6LookupBlock case6BlockCache 31).length = 77 := by decide

theorem case6BlockChunk31 : case6RangeCheck case6BlockOk 31 1 = true :=
  case6RangeCheck_one _ _ (case6BlockOK_of_coords 31 case6Block31CacheLength case6Block31Coordinates)

end Conjectures.Erdos.P931.FourThree
