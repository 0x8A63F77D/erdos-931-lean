module
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG0
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG1
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG2
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG3
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG4
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG5
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG6
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG7
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG8
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG9
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG10
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG11
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG12
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG13
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG14
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG15
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG16
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG17
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG18
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG19
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG20
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG21
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG22
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG23
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG24
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG25
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG26
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG27
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG28
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG29
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG30
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG31
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceRowsG32

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceEnumAllPrefix2 :
    case4RangeCheck (case4RowBlockCheck) 0 2 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 1 1 case4SourceBlock0Enum case4SourceBlock1Enum

theorem case4SourceEnumAllPrefix3 :
    case4RangeCheck (case4RowBlockCheck) 0 3 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 2 1 case4SourceEnumAllPrefix2 case4SourceBlock2Enum

theorem case4SourceEnumAllPrefix4 :
    case4RangeCheck (case4RowBlockCheck) 0 4 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 3 1 case4SourceEnumAllPrefix3 case4SourceBlock3Enum

theorem case4SourceEnumAllPrefix5 :
    case4RangeCheck (case4RowBlockCheck) 0 5 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 4 1 case4SourceEnumAllPrefix4 case4SourceBlock4Enum

theorem case4SourceEnumAllPrefix6 :
    case4RangeCheck (case4RowBlockCheck) 0 6 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 5 1 case4SourceEnumAllPrefix5 case4SourceBlock5Enum

theorem case4SourceEnumAllPrefix7 :
    case4RangeCheck (case4RowBlockCheck) 0 7 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 6 1 case4SourceEnumAllPrefix6 case4SourceBlock6Enum

theorem case4SourceEnumAllPrefix8 :
    case4RangeCheck (case4RowBlockCheck) 0 8 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 7 1 case4SourceEnumAllPrefix7 case4SourceBlock7Enum

theorem case4SourceEnumAllPrefix9 :
    case4RangeCheck (case4RowBlockCheck) 0 9 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 8 1 case4SourceEnumAllPrefix8 case4SourceBlock8Enum

theorem case4SourceEnumAllPrefix10 :
    case4RangeCheck (case4RowBlockCheck) 0 10 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 9 1 case4SourceEnumAllPrefix9 case4SourceBlock9Enum

theorem case4SourceEnumAllPrefix11 :
    case4RangeCheck (case4RowBlockCheck) 0 11 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 10 1 case4SourceEnumAllPrefix10 case4SourceBlock10Enum

theorem case4SourceEnumAllPrefix12 :
    case4RangeCheck (case4RowBlockCheck) 0 12 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 11 1 case4SourceEnumAllPrefix11 case4SourceBlock11Enum

theorem case4SourceEnumAllPrefix13 :
    case4RangeCheck (case4RowBlockCheck) 0 13 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 12 1 case4SourceEnumAllPrefix12 case4SourceBlock12Enum

theorem case4SourceEnumAllPrefix14 :
    case4RangeCheck (case4RowBlockCheck) 0 14 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 13 1 case4SourceEnumAllPrefix13 case4SourceBlock13Enum

theorem case4SourceEnumAllPrefix15 :
    case4RangeCheck (case4RowBlockCheck) 0 15 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 14 1 case4SourceEnumAllPrefix14 case4SourceBlock14Enum

theorem case4SourceEnumAllPrefix16 :
    case4RangeCheck (case4RowBlockCheck) 0 16 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 15 1 case4SourceEnumAllPrefix15 case4SourceBlock15Enum

theorem case4SourceEnumAllPrefix17 :
    case4RangeCheck (case4RowBlockCheck) 0 17 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 16 1 case4SourceEnumAllPrefix16 case4SourceBlock16Enum

theorem case4SourceEnumAllPrefix18 :
    case4RangeCheck (case4RowBlockCheck) 0 18 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 17 1 case4SourceEnumAllPrefix17 case4SourceBlock17Enum

theorem case4SourceEnumAllPrefix19 :
    case4RangeCheck (case4RowBlockCheck) 0 19 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 18 1 case4SourceEnumAllPrefix18 case4SourceBlock18Enum

theorem case4SourceEnumAllPrefix20 :
    case4RangeCheck (case4RowBlockCheck) 0 20 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 19 1 case4SourceEnumAllPrefix19 case4SourceBlock19Enum

theorem case4SourceEnumAllPrefix21 :
    case4RangeCheck (case4RowBlockCheck) 0 21 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 20 1 case4SourceEnumAllPrefix20 case4SourceBlock20Enum

theorem case4SourceEnumAllPrefix22 :
    case4RangeCheck (case4RowBlockCheck) 0 22 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 21 1 case4SourceEnumAllPrefix21 case4SourceBlock21Enum

theorem case4SourceEnumAllPrefix23 :
    case4RangeCheck (case4RowBlockCheck) 0 23 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 22 1 case4SourceEnumAllPrefix22 case4SourceBlock22Enum

theorem case4SourceEnumAllPrefix24 :
    case4RangeCheck (case4RowBlockCheck) 0 24 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 23 1 case4SourceEnumAllPrefix23 case4SourceBlock23Enum

theorem case4SourceEnumAllPrefix25 :
    case4RangeCheck (case4RowBlockCheck) 0 25 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 24 1 case4SourceEnumAllPrefix24 case4SourceBlock24Enum

theorem case4SourceEnumAllPrefix26 :
    case4RangeCheck (case4RowBlockCheck) 0 26 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 25 1 case4SourceEnumAllPrefix25 case4SourceBlock25Enum

theorem case4SourceEnumAllPrefix27 :
    case4RangeCheck (case4RowBlockCheck) 0 27 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 26 1 case4SourceEnumAllPrefix26 case4SourceBlock26Enum

theorem case4SourceEnumAllPrefix28 :
    case4RangeCheck (case4RowBlockCheck) 0 28 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 27 1 case4SourceEnumAllPrefix27 case4SourceBlock27Enum

theorem case4SourceEnumAllPrefix29 :
    case4RangeCheck (case4RowBlockCheck) 0 29 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 28 1 case4SourceEnumAllPrefix28 case4SourceBlock28Enum

theorem case4SourceEnumAllPrefix30 :
    case4RangeCheck (case4RowBlockCheck) 0 30 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 29 1 case4SourceEnumAllPrefix29 case4SourceBlock29Enum

theorem case4SourceEnumAllPrefix31 :
    case4RangeCheck (case4RowBlockCheck) 0 31 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 30 1 case4SourceEnumAllPrefix30 case4SourceBlock30Enum

theorem case4SourceEnumAllPrefix32 :
    case4RangeCheck (case4RowBlockCheck) 0 32 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 31 1 case4SourceEnumAllPrefix31 case4SourceBlock31Enum

theorem case4SourceEnumAllPrefix33 :
    case4RangeCheck (case4RowBlockCheck) 0 33 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 32 1 case4SourceEnumAllPrefix32 case4SourceBlock32Enum

theorem case4SourceEnumAllPrefix34 :
    case4RangeCheck (case4RowBlockCheck) 0 34 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 33 1 case4SourceEnumAllPrefix33 case4SourceBlock33Enum

theorem case4SourceEnumAllPrefix35 :
    case4RangeCheck (case4RowBlockCheck) 0 35 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 34 1 case4SourceEnumAllPrefix34 case4SourceBlock34Enum

theorem case4SourceEnumAllPrefix36 :
    case4RangeCheck (case4RowBlockCheck) 0 36 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 35 1 case4SourceEnumAllPrefix35 case4SourceBlock35Enum

theorem case4SourceEnumAllPrefix37 :
    case4RangeCheck (case4RowBlockCheck) 0 37 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 36 1 case4SourceEnumAllPrefix36 case4SourceBlock36Enum

theorem case4SourceEnumAllPrefix38 :
    case4RangeCheck (case4RowBlockCheck) 0 38 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 37 1 case4SourceEnumAllPrefix37 case4SourceBlock37Enum

theorem case4SourceEnumAllPrefix39 :
    case4RangeCheck (case4RowBlockCheck) 0 39 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 38 1 case4SourceEnumAllPrefix38 case4SourceBlock38Enum

theorem case4SourceEnumAllPrefix40 :
    case4RangeCheck (case4RowBlockCheck) 0 40 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 39 1 case4SourceEnumAllPrefix39 case4SourceBlock39Enum

theorem case4SourceEnumAllPrefix41 :
    case4RangeCheck (case4RowBlockCheck) 0 41 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 40 1 case4SourceEnumAllPrefix40 case4SourceBlock40Enum

theorem case4SourceEnumAllPrefix42 :
    case4RangeCheck (case4RowBlockCheck) 0 42 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 41 1 case4SourceEnumAllPrefix41 case4SourceBlock41Enum

theorem case4SourceEnumAllPrefix43 :
    case4RangeCheck (case4RowBlockCheck) 0 43 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 42 1 case4SourceEnumAllPrefix42 case4SourceBlock42Enum

theorem case4SourceEnumAllPrefix44 :
    case4RangeCheck (case4RowBlockCheck) 0 44 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 43 1 case4SourceEnumAllPrefix43 case4SourceBlock43Enum

theorem case4SourceEnumAllPrefix45 :
    case4RangeCheck (case4RowBlockCheck) 0 45 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 44 1 case4SourceEnumAllPrefix44 case4SourceBlock44Enum

theorem case4SourceEnumAllPrefix46 :
    case4RangeCheck (case4RowBlockCheck) 0 46 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 45 1 case4SourceEnumAllPrefix45 case4SourceBlock45Enum

theorem case4SourceEnumAllPrefix47 :
    case4RangeCheck (case4RowBlockCheck) 0 47 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 46 1 case4SourceEnumAllPrefix46 case4SourceBlock46Enum

theorem case4SourceEnumAllPrefix48 :
    case4RangeCheck (case4RowBlockCheck) 0 48 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 47 1 case4SourceEnumAllPrefix47 case4SourceBlock47Enum

theorem case4SourceEnumAllPrefix49 :
    case4RangeCheck (case4RowBlockCheck) 0 49 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 48 1 case4SourceEnumAllPrefix48 case4SourceBlock48Enum

theorem case4SourceEnumAllPrefix50 :
    case4RangeCheck (case4RowBlockCheck) 0 50 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 49 1 case4SourceEnumAllPrefix49 case4SourceBlock49Enum

theorem case4SourceEnumAllPrefix51 :
    case4RangeCheck (case4RowBlockCheck) 0 51 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 50 1 case4SourceEnumAllPrefix50 case4SourceBlock50Enum

theorem case4SourceEnumAllPrefix52 :
    case4RangeCheck (case4RowBlockCheck) 0 52 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 51 1 case4SourceEnumAllPrefix51 case4SourceBlock51Enum

theorem case4SourceEnumAllPrefix53 :
    case4RangeCheck (case4RowBlockCheck) 0 53 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 52 1 case4SourceEnumAllPrefix52 case4SourceBlock52Enum

theorem case4SourceEnumAllPrefix54 :
    case4RangeCheck (case4RowBlockCheck) 0 54 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 53 1 case4SourceEnumAllPrefix53 case4SourceBlock53Enum

theorem case4SourceEnumAllPrefix55 :
    case4RangeCheck (case4RowBlockCheck) 0 55 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 54 1 case4SourceEnumAllPrefix54 case4SourceBlock54Enum

theorem case4SourceEnumAllPrefix56 :
    case4RangeCheck (case4RowBlockCheck) 0 56 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 55 1 case4SourceEnumAllPrefix55 case4SourceBlock55Enum

theorem case4SourceEnumAllPrefix57 :
    case4RangeCheck (case4RowBlockCheck) 0 57 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 56 1 case4SourceEnumAllPrefix56 case4SourceBlock56Enum

theorem case4SourceEnumAllPrefix58 :
    case4RangeCheck (case4RowBlockCheck) 0 58 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 57 1 case4SourceEnumAllPrefix57 case4SourceBlock57Enum

theorem case4SourceEnumAllPrefix59 :
    case4RangeCheck (case4RowBlockCheck) 0 59 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 58 1 case4SourceEnumAllPrefix58 case4SourceBlock58Enum

theorem case4SourceEnumAllPrefix60 :
    case4RangeCheck (case4RowBlockCheck) 0 60 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 59 1 case4SourceEnumAllPrefix59 case4SourceBlock59Enum

theorem case4SourceEnumAllPrefix61 :
    case4RangeCheck (case4RowBlockCheck) 0 61 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 60 1 case4SourceEnumAllPrefix60 case4SourceBlock60Enum

theorem case4SourceEnumAllPrefix62 :
    case4RangeCheck (case4RowBlockCheck) 0 62 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 61 1 case4SourceEnumAllPrefix61 case4SourceBlock61Enum

theorem case4SourceEnumAllPrefix63 :
    case4RangeCheck (case4RowBlockCheck) 0 63 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 62 1 case4SourceEnumAllPrefix62 case4SourceBlock62Enum

theorem case4SourceEnumAllPrefix64 :
    case4RangeCheck (case4RowBlockCheck) 0 64 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 63 1 case4SourceEnumAllPrefix63 case4SourceBlock63Enum

theorem case4SourceEnumAllPrefix65 :
    case4RangeCheck (case4RowBlockCheck) 0 65 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 64 1 case4SourceEnumAllPrefix64 case4SourceBlock64Enum

theorem case4SourceEnumAllPrefix66 :
    case4RangeCheck (case4RowBlockCheck) 0 66 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 65 1 case4SourceEnumAllPrefix65 case4SourceBlock65Enum

theorem case4SourceEnumAllPrefix67 :
    case4RangeCheck (case4RowBlockCheck) 0 67 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 66 1 case4SourceEnumAllPrefix66 case4SourceBlock66Enum

theorem case4SourceEnumAllPrefix68 :
    case4RangeCheck (case4RowBlockCheck) 0 68 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 67 1 case4SourceEnumAllPrefix67 case4SourceBlock67Enum

theorem case4SourceEnumAllPrefix69 :
    case4RangeCheck (case4RowBlockCheck) 0 69 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 68 1 case4SourceEnumAllPrefix68 case4SourceBlock68Enum

theorem case4SourceEnumAllPrefix70 :
    case4RangeCheck (case4RowBlockCheck) 0 70 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 69 1 case4SourceEnumAllPrefix69 case4SourceBlock69Enum

theorem case4SourceEnumAllPrefix71 :
    case4RangeCheck (case4RowBlockCheck) 0 71 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 70 1 case4SourceEnumAllPrefix70 case4SourceBlock70Enum

theorem case4SourceEnumAllPrefix72 :
    case4RangeCheck (case4RowBlockCheck) 0 72 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 71 1 case4SourceEnumAllPrefix71 case4SourceBlock71Enum

theorem case4SourceEnumAllPrefix73 :
    case4RangeCheck (case4RowBlockCheck) 0 73 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 72 1 case4SourceEnumAllPrefix72 case4SourceBlock72Enum

theorem case4SourceEnumAllPrefix74 :
    case4RangeCheck (case4RowBlockCheck) 0 74 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 73 1 case4SourceEnumAllPrefix73 case4SourceBlock73Enum

theorem case4SourceEnumAllPrefix75 :
    case4RangeCheck (case4RowBlockCheck) 0 75 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 74 1 case4SourceEnumAllPrefix74 case4SourceBlock74Enum

theorem case4SourceEnumAllPrefix76 :
    case4RangeCheck (case4RowBlockCheck) 0 76 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 75 1 case4SourceEnumAllPrefix75 case4SourceBlock75Enum

theorem case4SourceEnumAllPrefix77 :
    case4RangeCheck (case4RowBlockCheck) 0 77 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 76 1 case4SourceEnumAllPrefix76 case4SourceBlock76Enum

theorem case4SourceEnumAllPrefix78 :
    case4RangeCheck (case4RowBlockCheck) 0 78 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 77 1 case4SourceEnumAllPrefix77 case4SourceBlock77Enum

theorem case4SourceEnumAllPrefix79 :
    case4RangeCheck (case4RowBlockCheck) 0 79 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 78 1 case4SourceEnumAllPrefix78 case4SourceBlock78Enum

theorem case4SourceEnumAllPrefix80 :
    case4RangeCheck (case4RowBlockCheck) 0 80 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 79 1 case4SourceEnumAllPrefix79 case4SourceBlock79Enum

theorem case4SourceEnumAllPrefix81 :
    case4RangeCheck (case4RowBlockCheck) 0 81 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 80 1 case4SourceEnumAllPrefix80 case4SourceBlock80Enum

theorem case4SourceEnumAllPrefix82 :
    case4RangeCheck (case4RowBlockCheck) 0 82 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 81 1 case4SourceEnumAllPrefix81 case4SourceBlock81Enum

theorem case4SourceEnumAllPrefix83 :
    case4RangeCheck (case4RowBlockCheck) 0 83 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 82 1 case4SourceEnumAllPrefix82 case4SourceBlock82Enum

theorem case4SourceEnumAllPrefix84 :
    case4RangeCheck (case4RowBlockCheck) 0 84 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 83 1 case4SourceEnumAllPrefix83 case4SourceBlock83Enum

theorem case4SourceEnumAllPrefix85 :
    case4RangeCheck (case4RowBlockCheck) 0 85 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 84 1 case4SourceEnumAllPrefix84 case4SourceBlock84Enum

theorem case4SourceEnumAllPrefix86 :
    case4RangeCheck (case4RowBlockCheck) 0 86 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 85 1 case4SourceEnumAllPrefix85 case4SourceBlock85Enum

theorem case4SourceEnumAllPrefix87 :
    case4RangeCheck (case4RowBlockCheck) 0 87 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 86 1 case4SourceEnumAllPrefix86 case4SourceBlock86Enum

theorem case4SourceEnumAllPrefix88 :
    case4RangeCheck (case4RowBlockCheck) 0 88 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 87 1 case4SourceEnumAllPrefix87 case4SourceBlock87Enum

theorem case4SourceEnumAllPrefix89 :
    case4RangeCheck (case4RowBlockCheck) 0 89 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 88 1 case4SourceEnumAllPrefix88 case4SourceBlock88Enum

theorem case4SourceEnumAllPrefix90 :
    case4RangeCheck (case4RowBlockCheck) 0 90 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 89 1 case4SourceEnumAllPrefix89 case4SourceBlock89Enum

theorem case4SourceEnumAllPrefix91 :
    case4RangeCheck (case4RowBlockCheck) 0 91 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 90 1 case4SourceEnumAllPrefix90 case4SourceBlock90Enum

theorem case4SourceEnumAllPrefix92 :
    case4RangeCheck (case4RowBlockCheck) 0 92 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 91 1 case4SourceEnumAllPrefix91 case4SourceBlock91Enum

theorem case4SourceEnumAllPrefix93 :
    case4RangeCheck (case4RowBlockCheck) 0 93 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 92 1 case4SourceEnumAllPrefix92 case4SourceBlock92Enum

theorem case4SourceEnumAllPrefix94 :
    case4RangeCheck (case4RowBlockCheck) 0 94 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 93 1 case4SourceEnumAllPrefix93 case4SourceBlock93Enum

theorem case4SourceEnumAllPrefix95 :
    case4RangeCheck (case4RowBlockCheck) 0 95 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 94 1 case4SourceEnumAllPrefix94 case4SourceBlock94Enum

theorem case4SourceEnumAllPrefix96 :
    case4RangeCheck (case4RowBlockCheck) 0 96 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 95 1 case4SourceEnumAllPrefix95 case4SourceBlock95Enum

theorem case4SourceEnumAllPrefix97 :
    case4RangeCheck (case4RowBlockCheck) 0 97 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 96 1 case4SourceEnumAllPrefix96 case4SourceBlock96Enum

theorem case4SourceEnumAllPrefix98 :
    case4RangeCheck (case4RowBlockCheck) 0 98 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 97 1 case4SourceEnumAllPrefix97 case4SourceBlock97Enum

theorem case4SourceEnumAllPrefix99 :
    case4RangeCheck (case4RowBlockCheck) 0 99 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 98 1 case4SourceEnumAllPrefix98 case4SourceBlock98Enum

theorem case4SourceEnumAllPrefix100 :
    case4RangeCheck (case4RowBlockCheck) 0 100 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 99 1 case4SourceEnumAllPrefix99 case4SourceBlock99Enum

theorem case4SourceEnumAllPrefix101 :
    case4RangeCheck (case4RowBlockCheck) 0 101 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 100 1 case4SourceEnumAllPrefix100 case4SourceBlock100Enum

theorem case4SourceEnumAllPrefix102 :
    case4RangeCheck (case4RowBlockCheck) 0 102 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 101 1 case4SourceEnumAllPrefix101 case4SourceBlock101Enum

theorem case4SourceEnumAllPrefix103 :
    case4RangeCheck (case4RowBlockCheck) 0 103 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 102 1 case4SourceEnumAllPrefix102 case4SourceBlock102Enum

theorem case4SourceEnumAllPrefix104 :
    case4RangeCheck (case4RowBlockCheck) 0 104 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 103 1 case4SourceEnumAllPrefix103 case4SourceBlock103Enum

theorem case4SourceEnumAllPrefix105 :
    case4RangeCheck (case4RowBlockCheck) 0 105 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 104 1 case4SourceEnumAllPrefix104 case4SourceBlock104Enum

theorem case4SourceEnumAllPrefix106 :
    case4RangeCheck (case4RowBlockCheck) 0 106 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 105 1 case4SourceEnumAllPrefix105 case4SourceBlock105Enum

theorem case4SourceEnumAllPrefix107 :
    case4RangeCheck (case4RowBlockCheck) 0 107 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 106 1 case4SourceEnumAllPrefix106 case4SourceBlock106Enum

theorem case4SourceEnumAllPrefix108 :
    case4RangeCheck (case4RowBlockCheck) 0 108 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 107 1 case4SourceEnumAllPrefix107 case4SourceBlock107Enum

theorem case4SourceEnumAllPrefix109 :
    case4RangeCheck (case4RowBlockCheck) 0 109 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 108 1 case4SourceEnumAllPrefix108 case4SourceBlock108Enum

theorem case4SourceEnumAllPrefix110 :
    case4RangeCheck (case4RowBlockCheck) 0 110 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 109 1 case4SourceEnumAllPrefix109 case4SourceBlock109Enum

theorem case4SourceEnumAllPrefix111 :
    case4RangeCheck (case4RowBlockCheck) 0 111 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 110 1 case4SourceEnumAllPrefix110 case4SourceBlock110Enum

theorem case4SourceEnumAllPrefix112 :
    case4RangeCheck (case4RowBlockCheck) 0 112 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 111 1 case4SourceEnumAllPrefix111 case4SourceBlock111Enum

theorem case4SourceEnumAllPrefix113 :
    case4RangeCheck (case4RowBlockCheck) 0 113 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 112 1 case4SourceEnumAllPrefix112 case4SourceBlock112Enum

theorem case4SourceEnumAllPrefix114 :
    case4RangeCheck (case4RowBlockCheck) 0 114 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 113 1 case4SourceEnumAllPrefix113 case4SourceBlock113Enum

theorem case4SourceEnumAllPrefix115 :
    case4RangeCheck (case4RowBlockCheck) 0 115 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 114 1 case4SourceEnumAllPrefix114 case4SourceBlock114Enum

theorem case4SourceEnumAllPrefix116 :
    case4RangeCheck (case4RowBlockCheck) 0 116 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 115 1 case4SourceEnumAllPrefix115 case4SourceBlock115Enum

theorem case4SourceEnumAllPrefix117 :
    case4RangeCheck (case4RowBlockCheck) 0 117 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 116 1 case4SourceEnumAllPrefix116 case4SourceBlock116Enum

theorem case4SourceEnumAllPrefix118 :
    case4RangeCheck (case4RowBlockCheck) 0 118 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 117 1 case4SourceEnumAllPrefix117 case4SourceBlock117Enum

theorem case4SourceEnumAllPrefix119 :
    case4RangeCheck (case4RowBlockCheck) 0 119 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 118 1 case4SourceEnumAllPrefix118 case4SourceBlock118Enum

theorem case4SourceEnumAllPrefix120 :
    case4RangeCheck (case4RowBlockCheck) 0 120 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 119 1 case4SourceEnumAllPrefix119 case4SourceBlock119Enum

theorem case4SourceEnumAllPrefix121 :
    case4RangeCheck (case4RowBlockCheck) 0 121 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 120 1 case4SourceEnumAllPrefix120 case4SourceBlock120Enum

theorem case4SourceEnumAllPrefix122 :
    case4RangeCheck (case4RowBlockCheck) 0 122 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 121 1 case4SourceEnumAllPrefix121 case4SourceBlock121Enum

theorem case4SourceEnumAllPrefix123 :
    case4RangeCheck (case4RowBlockCheck) 0 123 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 122 1 case4SourceEnumAllPrefix122 case4SourceBlock122Enum

theorem case4SourceEnumAllPrefix124 :
    case4RangeCheck (case4RowBlockCheck) 0 124 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 123 1 case4SourceEnumAllPrefix123 case4SourceBlock123Enum

theorem case4SourceEnumAllPrefix125 :
    case4RangeCheck (case4RowBlockCheck) 0 125 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 124 1 case4SourceEnumAllPrefix124 case4SourceBlock124Enum

theorem case4SourceEnumAllPrefix126 :
    case4RangeCheck (case4RowBlockCheck) 0 126 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 125 1 case4SourceEnumAllPrefix125 case4SourceBlock125Enum

theorem case4SourceEnumAllPrefix127 :
    case4RangeCheck (case4RowBlockCheck) 0 127 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 126 1 case4SourceEnumAllPrefix126 case4SourceBlock126Enum

theorem case4SourceEnumAllPrefix128 :
    case4RangeCheck (case4RowBlockCheck) 0 128 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 127 1 case4SourceEnumAllPrefix127 case4SourceBlock127Enum

theorem case4SourceEnumAllPrefix129 :
    case4RangeCheck (case4RowBlockCheck) 0 129 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 128 1 case4SourceEnumAllPrefix128 case4SourceBlock128Enum

theorem case4SourceEnumAllPrefix130 :
    case4RangeCheck (case4RowBlockCheck) 0 130 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 129 1 case4SourceEnumAllPrefix129 case4SourceBlock129Enum

theorem case4SourceEnumAllPrefix131 :
    case4RangeCheck (case4RowBlockCheck) 0 131 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 130 1 case4SourceEnumAllPrefix130 case4SourceBlock130Enum

theorem case4SourceEnumAllPrefix132 :
    case4RangeCheck (case4RowBlockCheck) 0 132 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 131 1 case4SourceEnumAllPrefix131 case4SourceBlock131Enum

theorem case4SourceEnumAllPrefix133 :
    case4RangeCheck (case4RowBlockCheck) 0 133 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 132 1 case4SourceEnumAllPrefix132 case4SourceBlock132Enum

theorem case4SourceEnumAllPrefix134 :
    case4RangeCheck (case4RowBlockCheck) 0 134 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 133 1 case4SourceEnumAllPrefix133 case4SourceBlock133Enum

theorem case4SourceEnumAllPrefix135 :
    case4RangeCheck (case4RowBlockCheck) 0 135 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 134 1 case4SourceEnumAllPrefix134 case4SourceBlock134Enum

theorem case4SourceEnumAllPrefix136 :
    case4RangeCheck (case4RowBlockCheck) 0 136 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 135 1 case4SourceEnumAllPrefix135 case4SourceBlock135Enum

theorem case4SourceEnumAllPrefix137 :
    case4RangeCheck (case4RowBlockCheck) 0 137 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 136 1 case4SourceEnumAllPrefix136 case4SourceBlock136Enum

theorem case4SourceEnumAllPrefix138 :
    case4RangeCheck (case4RowBlockCheck) 0 138 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 137 1 case4SourceEnumAllPrefix137 case4SourceBlock137Enum

theorem case4SourceEnumAllPrefix139 :
    case4RangeCheck (case4RowBlockCheck) 0 139 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 138 1 case4SourceEnumAllPrefix138 case4SourceBlock138Enum

theorem case4SourceEnumAllPrefix140 :
    case4RangeCheck (case4RowBlockCheck) 0 140 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 139 1 case4SourceEnumAllPrefix139 case4SourceBlock139Enum

theorem case4SourceEnumAllPrefix141 :
    case4RangeCheck (case4RowBlockCheck) 0 141 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 140 1 case4SourceEnumAllPrefix140 case4SourceBlock140Enum

theorem case4SourceEnumAllPrefix142 :
    case4RangeCheck (case4RowBlockCheck) 0 142 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 141 1 case4SourceEnumAllPrefix141 case4SourceBlock141Enum

theorem case4SourceEnumAllPrefix143 :
    case4RangeCheck (case4RowBlockCheck) 0 143 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 142 1 case4SourceEnumAllPrefix142 case4SourceBlock142Enum

theorem case4SourceEnumAll :
    case4RangeCheck (case4RowBlockCheck) 0 144 = true :=
  case4RangeCheck_join (case4RowBlockCheck) 0 143 1 case4SourceEnumAllPrefix143 case4SourceBlock143Enum

theorem case4SourceRowsAllPrefix2 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 2 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 1 1 case4SourceBlock0Rows case4SourceBlock1Rows

theorem case4SourceRowsAllPrefix3 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 3 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 2 1 case4SourceRowsAllPrefix2 case4SourceBlock2Rows

theorem case4SourceRowsAllPrefix4 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 4 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 3 1 case4SourceRowsAllPrefix3 case4SourceBlock3Rows

theorem case4SourceRowsAllPrefix5 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 5 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 4 1 case4SourceRowsAllPrefix4 case4SourceBlock4Rows

theorem case4SourceRowsAllPrefix6 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 6 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 5 1 case4SourceRowsAllPrefix5 case4SourceBlock5Rows

theorem case4SourceRowsAllPrefix7 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 7 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 6 1 case4SourceRowsAllPrefix6 case4SourceBlock6Rows

theorem case4SourceRowsAllPrefix8 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 8 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 7 1 case4SourceRowsAllPrefix7 case4SourceBlock7Rows

theorem case4SourceRowsAllPrefix9 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 9 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 8 1 case4SourceRowsAllPrefix8 case4SourceBlock8Rows

theorem case4SourceRowsAllPrefix10 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 10 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 9 1 case4SourceRowsAllPrefix9 case4SourceBlock9Rows

theorem case4SourceRowsAllPrefix11 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 11 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 10 1 case4SourceRowsAllPrefix10 case4SourceBlock10Rows

theorem case4SourceRowsAllPrefix12 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 12 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 11 1 case4SourceRowsAllPrefix11 case4SourceBlock11Rows

theorem case4SourceRowsAllPrefix13 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 13 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 12 1 case4SourceRowsAllPrefix12 case4SourceBlock12Rows

theorem case4SourceRowsAllPrefix14 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 14 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 13 1 case4SourceRowsAllPrefix13 case4SourceBlock13Rows

theorem case4SourceRowsAllPrefix15 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 15 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 14 1 case4SourceRowsAllPrefix14 case4SourceBlock14Rows

theorem case4SourceRowsAllPrefix16 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 16 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 15 1 case4SourceRowsAllPrefix15 case4SourceBlock15Rows

theorem case4SourceRowsAllPrefix17 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 17 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 16 1 case4SourceRowsAllPrefix16 case4SourceBlock16Rows

theorem case4SourceRowsAllPrefix18 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 18 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 17 1 case4SourceRowsAllPrefix17 case4SourceBlock17Rows

theorem case4SourceRowsAllPrefix19 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 19 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 18 1 case4SourceRowsAllPrefix18 case4SourceBlock18Rows

theorem case4SourceRowsAllPrefix20 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 20 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 19 1 case4SourceRowsAllPrefix19 case4SourceBlock19Rows

theorem case4SourceRowsAllPrefix21 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 21 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 20 1 case4SourceRowsAllPrefix20 case4SourceBlock20Rows

theorem case4SourceRowsAllPrefix22 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 22 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 21 1 case4SourceRowsAllPrefix21 case4SourceBlock21Rows

theorem case4SourceRowsAllPrefix23 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 23 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 22 1 case4SourceRowsAllPrefix22 case4SourceBlock22Rows

theorem case4SourceRowsAllPrefix24 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 24 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 23 1 case4SourceRowsAllPrefix23 case4SourceBlock23Rows

theorem case4SourceRowsAllPrefix25 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 25 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 24 1 case4SourceRowsAllPrefix24 case4SourceBlock24Rows

theorem case4SourceRowsAllPrefix26 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 26 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 25 1 case4SourceRowsAllPrefix25 case4SourceBlock25Rows

theorem case4SourceRowsAllPrefix27 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 27 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 26 1 case4SourceRowsAllPrefix26 case4SourceBlock26Rows

theorem case4SourceRowsAllPrefix28 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 28 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 27 1 case4SourceRowsAllPrefix27 case4SourceBlock27Rows

theorem case4SourceRowsAllPrefix29 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 29 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 28 1 case4SourceRowsAllPrefix28 case4SourceBlock28Rows

theorem case4SourceRowsAllPrefix30 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 30 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 29 1 case4SourceRowsAllPrefix29 case4SourceBlock29Rows

theorem case4SourceRowsAllPrefix31 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 31 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 30 1 case4SourceRowsAllPrefix30 case4SourceBlock30Rows

theorem case4SourceRowsAllPrefix32 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 32 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 31 1 case4SourceRowsAllPrefix31 case4SourceBlock31Rows

theorem case4SourceRowsAllPrefix33 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 33 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 32 1 case4SourceRowsAllPrefix32 case4SourceBlock32Rows

theorem case4SourceRowsAllPrefix34 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 34 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 33 1 case4SourceRowsAllPrefix33 case4SourceBlock33Rows

theorem case4SourceRowsAllPrefix35 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 35 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 34 1 case4SourceRowsAllPrefix34 case4SourceBlock34Rows

theorem case4SourceRowsAllPrefix36 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 36 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 35 1 case4SourceRowsAllPrefix35 case4SourceBlock35Rows

theorem case4SourceRowsAllPrefix37 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 37 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 36 1 case4SourceRowsAllPrefix36 case4SourceBlock36Rows

theorem case4SourceRowsAllPrefix38 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 38 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 37 1 case4SourceRowsAllPrefix37 case4SourceBlock37Rows

theorem case4SourceRowsAllPrefix39 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 39 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 38 1 case4SourceRowsAllPrefix38 case4SourceBlock38Rows

theorem case4SourceRowsAllPrefix40 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 40 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 39 1 case4SourceRowsAllPrefix39 case4SourceBlock39Rows

theorem case4SourceRowsAllPrefix41 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 41 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 40 1 case4SourceRowsAllPrefix40 case4SourceBlock40Rows

theorem case4SourceRowsAllPrefix42 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 42 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 41 1 case4SourceRowsAllPrefix41 case4SourceBlock41Rows

theorem case4SourceRowsAllPrefix43 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 43 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 42 1 case4SourceRowsAllPrefix42 case4SourceBlock42Rows

theorem case4SourceRowsAllPrefix44 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 44 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 43 1 case4SourceRowsAllPrefix43 case4SourceBlock43Rows

theorem case4SourceRowsAllPrefix45 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 45 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 44 1 case4SourceRowsAllPrefix44 case4SourceBlock44Rows

theorem case4SourceRowsAllPrefix46 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 46 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 45 1 case4SourceRowsAllPrefix45 case4SourceBlock45Rows

theorem case4SourceRowsAllPrefix47 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 47 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 46 1 case4SourceRowsAllPrefix46 case4SourceBlock46Rows

theorem case4SourceRowsAllPrefix48 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 48 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 47 1 case4SourceRowsAllPrefix47 case4SourceBlock47Rows

theorem case4SourceRowsAllPrefix49 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 49 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 48 1 case4SourceRowsAllPrefix48 case4SourceBlock48Rows

theorem case4SourceRowsAllPrefix50 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 50 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 49 1 case4SourceRowsAllPrefix49 case4SourceBlock49Rows

theorem case4SourceRowsAllPrefix51 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 51 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 50 1 case4SourceRowsAllPrefix50 case4SourceBlock50Rows

theorem case4SourceRowsAllPrefix52 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 52 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 51 1 case4SourceRowsAllPrefix51 case4SourceBlock51Rows

theorem case4SourceRowsAllPrefix53 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 53 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 52 1 case4SourceRowsAllPrefix52 case4SourceBlock52Rows

theorem case4SourceRowsAllPrefix54 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 54 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 53 1 case4SourceRowsAllPrefix53 case4SourceBlock53Rows

theorem case4SourceRowsAllPrefix55 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 55 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 54 1 case4SourceRowsAllPrefix54 case4SourceBlock54Rows

theorem case4SourceRowsAllPrefix56 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 56 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 55 1 case4SourceRowsAllPrefix55 case4SourceBlock55Rows

theorem case4SourceRowsAllPrefix57 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 57 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 56 1 case4SourceRowsAllPrefix56 case4SourceBlock56Rows

theorem case4SourceRowsAllPrefix58 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 58 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 57 1 case4SourceRowsAllPrefix57 case4SourceBlock57Rows

theorem case4SourceRowsAllPrefix59 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 59 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 58 1 case4SourceRowsAllPrefix58 case4SourceBlock58Rows

theorem case4SourceRowsAllPrefix60 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 60 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 59 1 case4SourceRowsAllPrefix59 case4SourceBlock59Rows

theorem case4SourceRowsAllPrefix61 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 61 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 60 1 case4SourceRowsAllPrefix60 case4SourceBlock60Rows

theorem case4SourceRowsAllPrefix62 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 62 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 61 1 case4SourceRowsAllPrefix61 case4SourceBlock61Rows

theorem case4SourceRowsAllPrefix63 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 63 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 62 1 case4SourceRowsAllPrefix62 case4SourceBlock62Rows

theorem case4SourceRowsAllPrefix64 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 64 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 63 1 case4SourceRowsAllPrefix63 case4SourceBlock63Rows

theorem case4SourceRowsAllPrefix65 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 65 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 64 1 case4SourceRowsAllPrefix64 case4SourceBlock64Rows

theorem case4SourceRowsAllPrefix66 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 66 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 65 1 case4SourceRowsAllPrefix65 case4SourceBlock65Rows

theorem case4SourceRowsAllPrefix67 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 67 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 66 1 case4SourceRowsAllPrefix66 case4SourceBlock66Rows

theorem case4SourceRowsAllPrefix68 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 68 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 67 1 case4SourceRowsAllPrefix67 case4SourceBlock67Rows

theorem case4SourceRowsAllPrefix69 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 69 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 68 1 case4SourceRowsAllPrefix68 case4SourceBlock68Rows

theorem case4SourceRowsAllPrefix70 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 70 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 69 1 case4SourceRowsAllPrefix69 case4SourceBlock69Rows

theorem case4SourceRowsAllPrefix71 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 71 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 70 1 case4SourceRowsAllPrefix70 case4SourceBlock70Rows

theorem case4SourceRowsAllPrefix72 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 72 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 71 1 case4SourceRowsAllPrefix71 case4SourceBlock71Rows

theorem case4SourceRowsAllPrefix73 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 73 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 72 1 case4SourceRowsAllPrefix72 case4SourceBlock72Rows

theorem case4SourceRowsAllPrefix74 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 74 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 73 1 case4SourceRowsAllPrefix73 case4SourceBlock73Rows

theorem case4SourceRowsAllPrefix75 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 75 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 74 1 case4SourceRowsAllPrefix74 case4SourceBlock74Rows

theorem case4SourceRowsAllPrefix76 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 76 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 75 1 case4SourceRowsAllPrefix75 case4SourceBlock75Rows

theorem case4SourceRowsAllPrefix77 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 77 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 76 1 case4SourceRowsAllPrefix76 case4SourceBlock76Rows

theorem case4SourceRowsAllPrefix78 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 78 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 77 1 case4SourceRowsAllPrefix77 case4SourceBlock77Rows

theorem case4SourceRowsAllPrefix79 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 79 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 78 1 case4SourceRowsAllPrefix78 case4SourceBlock78Rows

theorem case4SourceRowsAllPrefix80 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 80 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 79 1 case4SourceRowsAllPrefix79 case4SourceBlock79Rows

theorem case4SourceRowsAllPrefix81 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 81 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 80 1 case4SourceRowsAllPrefix80 case4SourceBlock80Rows

theorem case4SourceRowsAllPrefix82 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 82 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 81 1 case4SourceRowsAllPrefix81 case4SourceBlock81Rows

theorem case4SourceRowsAllPrefix83 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 83 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 82 1 case4SourceRowsAllPrefix82 case4SourceBlock82Rows

theorem case4SourceRowsAllPrefix84 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 84 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 83 1 case4SourceRowsAllPrefix83 case4SourceBlock83Rows

theorem case4SourceRowsAllPrefix85 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 85 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 84 1 case4SourceRowsAllPrefix84 case4SourceBlock84Rows

theorem case4SourceRowsAllPrefix86 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 86 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 85 1 case4SourceRowsAllPrefix85 case4SourceBlock85Rows

theorem case4SourceRowsAllPrefix87 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 87 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 86 1 case4SourceRowsAllPrefix86 case4SourceBlock86Rows

theorem case4SourceRowsAllPrefix88 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 88 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 87 1 case4SourceRowsAllPrefix87 case4SourceBlock87Rows

theorem case4SourceRowsAllPrefix89 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 89 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 88 1 case4SourceRowsAllPrefix88 case4SourceBlock88Rows

theorem case4SourceRowsAllPrefix90 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 90 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 89 1 case4SourceRowsAllPrefix89 case4SourceBlock89Rows

theorem case4SourceRowsAllPrefix91 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 91 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 90 1 case4SourceRowsAllPrefix90 case4SourceBlock90Rows

theorem case4SourceRowsAllPrefix92 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 92 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 91 1 case4SourceRowsAllPrefix91 case4SourceBlock91Rows

theorem case4SourceRowsAllPrefix93 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 93 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 92 1 case4SourceRowsAllPrefix92 case4SourceBlock92Rows

theorem case4SourceRowsAllPrefix94 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 94 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 93 1 case4SourceRowsAllPrefix93 case4SourceBlock93Rows

theorem case4SourceRowsAllPrefix95 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 95 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 94 1 case4SourceRowsAllPrefix94 case4SourceBlock94Rows

theorem case4SourceRowsAllPrefix96 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 96 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 95 1 case4SourceRowsAllPrefix95 case4SourceBlock95Rows

theorem case4SourceRowsAllPrefix97 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 97 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 96 1 case4SourceRowsAllPrefix96 case4SourceBlock96Rows

theorem case4SourceRowsAllPrefix98 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 98 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 97 1 case4SourceRowsAllPrefix97 case4SourceBlock97Rows

theorem case4SourceRowsAllPrefix99 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 99 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 98 1 case4SourceRowsAllPrefix98 case4SourceBlock98Rows

theorem case4SourceRowsAllPrefix100 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 100 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 99 1 case4SourceRowsAllPrefix99 case4SourceBlock99Rows

theorem case4SourceRowsAllPrefix101 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 101 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 100 1 case4SourceRowsAllPrefix100 case4SourceBlock100Rows

theorem case4SourceRowsAllPrefix102 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 102 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 101 1 case4SourceRowsAllPrefix101 case4SourceBlock101Rows

theorem case4SourceRowsAllPrefix103 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 103 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 102 1 case4SourceRowsAllPrefix102 case4SourceBlock102Rows

theorem case4SourceRowsAllPrefix104 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 104 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 103 1 case4SourceRowsAllPrefix103 case4SourceBlock103Rows

theorem case4SourceRowsAllPrefix105 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 105 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 104 1 case4SourceRowsAllPrefix104 case4SourceBlock104Rows

theorem case4SourceRowsAllPrefix106 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 106 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 105 1 case4SourceRowsAllPrefix105 case4SourceBlock105Rows

theorem case4SourceRowsAllPrefix107 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 107 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 106 1 case4SourceRowsAllPrefix106 case4SourceBlock106Rows

theorem case4SourceRowsAllPrefix108 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 108 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 107 1 case4SourceRowsAllPrefix107 case4SourceBlock107Rows

theorem case4SourceRowsAllPrefix109 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 109 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 108 1 case4SourceRowsAllPrefix108 case4SourceBlock108Rows

theorem case4SourceRowsAllPrefix110 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 110 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 109 1 case4SourceRowsAllPrefix109 case4SourceBlock109Rows

theorem case4SourceRowsAllPrefix111 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 111 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 110 1 case4SourceRowsAllPrefix110 case4SourceBlock110Rows

theorem case4SourceRowsAllPrefix112 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 112 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 111 1 case4SourceRowsAllPrefix111 case4SourceBlock111Rows

theorem case4SourceRowsAllPrefix113 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 113 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 112 1 case4SourceRowsAllPrefix112 case4SourceBlock112Rows

theorem case4SourceRowsAllPrefix114 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 114 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 113 1 case4SourceRowsAllPrefix113 case4SourceBlock113Rows

theorem case4SourceRowsAllPrefix115 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 115 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 114 1 case4SourceRowsAllPrefix114 case4SourceBlock114Rows

theorem case4SourceRowsAllPrefix116 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 116 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 115 1 case4SourceRowsAllPrefix115 case4SourceBlock115Rows

theorem case4SourceRowsAllPrefix117 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 117 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 116 1 case4SourceRowsAllPrefix116 case4SourceBlock116Rows

theorem case4SourceRowsAllPrefix118 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 118 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 117 1 case4SourceRowsAllPrefix117 case4SourceBlock117Rows

theorem case4SourceRowsAllPrefix119 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 119 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 118 1 case4SourceRowsAllPrefix118 case4SourceBlock118Rows

theorem case4SourceRowsAllPrefix120 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 120 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 119 1 case4SourceRowsAllPrefix119 case4SourceBlock119Rows

theorem case4SourceRowsAllPrefix121 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 121 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 120 1 case4SourceRowsAllPrefix120 case4SourceBlock120Rows

theorem case4SourceRowsAllPrefix122 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 122 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 121 1 case4SourceRowsAllPrefix121 case4SourceBlock121Rows

theorem case4SourceRowsAllPrefix123 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 123 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 122 1 case4SourceRowsAllPrefix122 case4SourceBlock122Rows

theorem case4SourceRowsAllPrefix124 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 124 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 123 1 case4SourceRowsAllPrefix123 case4SourceBlock123Rows

theorem case4SourceRowsAllPrefix125 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 125 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 124 1 case4SourceRowsAllPrefix124 case4SourceBlock124Rows

theorem case4SourceRowsAllPrefix126 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 126 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 125 1 case4SourceRowsAllPrefix125 case4SourceBlock125Rows

theorem case4SourceRowsAllPrefix127 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 127 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 126 1 case4SourceRowsAllPrefix126 case4SourceBlock126Rows

theorem case4SourceRowsAllPrefix128 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 128 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 127 1 case4SourceRowsAllPrefix127 case4SourceBlock127Rows

theorem case4SourceRowsAllPrefix129 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 129 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 128 1 case4SourceRowsAllPrefix128 case4SourceBlock128Rows

theorem case4SourceRowsAllPrefix130 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 130 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 129 1 case4SourceRowsAllPrefix129 case4SourceBlock129Rows

theorem case4SourceRowsAllPrefix131 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 131 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 130 1 case4SourceRowsAllPrefix130 case4SourceBlock130Rows

theorem case4SourceRowsAllPrefix132 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 132 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 131 1 case4SourceRowsAllPrefix131 case4SourceBlock131Rows

theorem case4SourceRowsAllPrefix133 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 133 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 132 1 case4SourceRowsAllPrefix132 case4SourceBlock132Rows

theorem case4SourceRowsAllPrefix134 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 134 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 133 1 case4SourceRowsAllPrefix133 case4SourceBlock133Rows

theorem case4SourceRowsAllPrefix135 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 135 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 134 1 case4SourceRowsAllPrefix134 case4SourceBlock134Rows

theorem case4SourceRowsAllPrefix136 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 136 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 135 1 case4SourceRowsAllPrefix135 case4SourceBlock135Rows

theorem case4SourceRowsAllPrefix137 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 137 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 136 1 case4SourceRowsAllPrefix136 case4SourceBlock136Rows

theorem case4SourceRowsAllPrefix138 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 138 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 137 1 case4SourceRowsAllPrefix137 case4SourceBlock137Rows

theorem case4SourceRowsAllPrefix139 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 139 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 138 1 case4SourceRowsAllPrefix138 case4SourceBlock138Rows

theorem case4SourceRowsAllPrefix140 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 140 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 139 1 case4SourceRowsAllPrefix139 case4SourceBlock139Rows

theorem case4SourceRowsAllPrefix141 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 141 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 140 1 case4SourceRowsAllPrefix140 case4SourceBlock140Rows

theorem case4SourceRowsAllPrefix142 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 142 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 141 1 case4SourceRowsAllPrefix141 case4SourceBlock141Rows

theorem case4SourceRowsAllPrefix143 :
    case4RangeCheck (case4ActualBlockRowsOK) 0 143 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 142 1 case4SourceRowsAllPrefix142 case4SourceBlock142Rows

theorem case4SourceRowsAll :
    case4RangeCheck (case4ActualBlockRowsOK) 0 144 = true :=
  case4RangeCheck_join (case4ActualBlockRowsOK) 0 143 1 case4SourceRowsAllPrefix143 case4SourceBlock143Rows

theorem case4SourceKeysAllPrefix2 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 2 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 1 1 case4SourceBlock0Keys case4SourceBlock1Keys

theorem case4SourceKeysAllPrefix3 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 3 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 2 1 case4SourceKeysAllPrefix2 case4SourceBlock2Keys

theorem case4SourceKeysAllPrefix4 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 4 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 3 1 case4SourceKeysAllPrefix3 case4SourceBlock3Keys

theorem case4SourceKeysAllPrefix5 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 5 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 4 1 case4SourceKeysAllPrefix4 case4SourceBlock4Keys

theorem case4SourceKeysAllPrefix6 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 6 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 5 1 case4SourceKeysAllPrefix5 case4SourceBlock5Keys

theorem case4SourceKeysAllPrefix7 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 7 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 6 1 case4SourceKeysAllPrefix6 case4SourceBlock6Keys

theorem case4SourceKeysAllPrefix8 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 8 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 7 1 case4SourceKeysAllPrefix7 case4SourceBlock7Keys

theorem case4SourceKeysAllPrefix9 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 9 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 8 1 case4SourceKeysAllPrefix8 case4SourceBlock8Keys

theorem case4SourceKeysAllPrefix10 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 10 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 9 1 case4SourceKeysAllPrefix9 case4SourceBlock9Keys

theorem case4SourceKeysAllPrefix11 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 11 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 10 1 case4SourceKeysAllPrefix10 case4SourceBlock10Keys

theorem case4SourceKeysAllPrefix12 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 12 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 11 1 case4SourceKeysAllPrefix11 case4SourceBlock11Keys

theorem case4SourceKeysAllPrefix13 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 13 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 12 1 case4SourceKeysAllPrefix12 case4SourceBlock12Keys

theorem case4SourceKeysAllPrefix14 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 14 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 13 1 case4SourceKeysAllPrefix13 case4SourceBlock13Keys

theorem case4SourceKeysAllPrefix15 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 15 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 14 1 case4SourceKeysAllPrefix14 case4SourceBlock14Keys

theorem case4SourceKeysAllPrefix16 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 16 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 15 1 case4SourceKeysAllPrefix15 case4SourceBlock15Keys

theorem case4SourceKeysAllPrefix17 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 17 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 16 1 case4SourceKeysAllPrefix16 case4SourceBlock16Keys

theorem case4SourceKeysAllPrefix18 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 18 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 17 1 case4SourceKeysAllPrefix17 case4SourceBlock17Keys

theorem case4SourceKeysAllPrefix19 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 19 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 18 1 case4SourceKeysAllPrefix18 case4SourceBlock18Keys

theorem case4SourceKeysAllPrefix20 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 20 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 19 1 case4SourceKeysAllPrefix19 case4SourceBlock19Keys

theorem case4SourceKeysAllPrefix21 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 21 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 20 1 case4SourceKeysAllPrefix20 case4SourceBlock20Keys

theorem case4SourceKeysAllPrefix22 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 22 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 21 1 case4SourceKeysAllPrefix21 case4SourceBlock21Keys

theorem case4SourceKeysAllPrefix23 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 23 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 22 1 case4SourceKeysAllPrefix22 case4SourceBlock22Keys

theorem case4SourceKeysAllPrefix24 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 24 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 23 1 case4SourceKeysAllPrefix23 case4SourceBlock23Keys

theorem case4SourceKeysAllPrefix25 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 25 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 24 1 case4SourceKeysAllPrefix24 case4SourceBlock24Keys

theorem case4SourceKeysAllPrefix26 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 26 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 25 1 case4SourceKeysAllPrefix25 case4SourceBlock25Keys

theorem case4SourceKeysAllPrefix27 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 27 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 26 1 case4SourceKeysAllPrefix26 case4SourceBlock26Keys

theorem case4SourceKeysAllPrefix28 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 28 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 27 1 case4SourceKeysAllPrefix27 case4SourceBlock27Keys

theorem case4SourceKeysAllPrefix29 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 29 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 28 1 case4SourceKeysAllPrefix28 case4SourceBlock28Keys

theorem case4SourceKeysAllPrefix30 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 30 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 29 1 case4SourceKeysAllPrefix29 case4SourceBlock29Keys

theorem case4SourceKeysAllPrefix31 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 31 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 30 1 case4SourceKeysAllPrefix30 case4SourceBlock30Keys

theorem case4SourceKeysAllPrefix32 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 32 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 31 1 case4SourceKeysAllPrefix31 case4SourceBlock31Keys

theorem case4SourceKeysAllPrefix33 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 33 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 32 1 case4SourceKeysAllPrefix32 case4SourceBlock32Keys

theorem case4SourceKeysAllPrefix34 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 34 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 33 1 case4SourceKeysAllPrefix33 case4SourceBlock33Keys

theorem case4SourceKeysAllPrefix35 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 35 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 34 1 case4SourceKeysAllPrefix34 case4SourceBlock34Keys

theorem case4SourceKeysAllPrefix36 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 36 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 35 1 case4SourceKeysAllPrefix35 case4SourceBlock35Keys

theorem case4SourceKeysAllPrefix37 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 37 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 36 1 case4SourceKeysAllPrefix36 case4SourceBlock36Keys

theorem case4SourceKeysAllPrefix38 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 38 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 37 1 case4SourceKeysAllPrefix37 case4SourceBlock37Keys

theorem case4SourceKeysAllPrefix39 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 39 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 38 1 case4SourceKeysAllPrefix38 case4SourceBlock38Keys

theorem case4SourceKeysAllPrefix40 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 40 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 39 1 case4SourceKeysAllPrefix39 case4SourceBlock39Keys

theorem case4SourceKeysAllPrefix41 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 41 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 40 1 case4SourceKeysAllPrefix40 case4SourceBlock40Keys

theorem case4SourceKeysAllPrefix42 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 42 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 41 1 case4SourceKeysAllPrefix41 case4SourceBlock41Keys

theorem case4SourceKeysAllPrefix43 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 43 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 42 1 case4SourceKeysAllPrefix42 case4SourceBlock42Keys

theorem case4SourceKeysAllPrefix44 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 44 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 43 1 case4SourceKeysAllPrefix43 case4SourceBlock43Keys

theorem case4SourceKeysAllPrefix45 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 45 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 44 1 case4SourceKeysAllPrefix44 case4SourceBlock44Keys

theorem case4SourceKeysAllPrefix46 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 46 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 45 1 case4SourceKeysAllPrefix45 case4SourceBlock45Keys

theorem case4SourceKeysAllPrefix47 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 47 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 46 1 case4SourceKeysAllPrefix46 case4SourceBlock46Keys

theorem case4SourceKeysAllPrefix48 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 48 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 47 1 case4SourceKeysAllPrefix47 case4SourceBlock47Keys

theorem case4SourceKeysAllPrefix49 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 49 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 48 1 case4SourceKeysAllPrefix48 case4SourceBlock48Keys

theorem case4SourceKeysAllPrefix50 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 50 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 49 1 case4SourceKeysAllPrefix49 case4SourceBlock49Keys

theorem case4SourceKeysAllPrefix51 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 51 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 50 1 case4SourceKeysAllPrefix50 case4SourceBlock50Keys

theorem case4SourceKeysAllPrefix52 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 52 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 51 1 case4SourceKeysAllPrefix51 case4SourceBlock51Keys

theorem case4SourceKeysAllPrefix53 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 53 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 52 1 case4SourceKeysAllPrefix52 case4SourceBlock52Keys

theorem case4SourceKeysAllPrefix54 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 54 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 53 1 case4SourceKeysAllPrefix53 case4SourceBlock53Keys

theorem case4SourceKeysAllPrefix55 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 55 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 54 1 case4SourceKeysAllPrefix54 case4SourceBlock54Keys

theorem case4SourceKeysAllPrefix56 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 56 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 55 1 case4SourceKeysAllPrefix55 case4SourceBlock55Keys

theorem case4SourceKeysAllPrefix57 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 57 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 56 1 case4SourceKeysAllPrefix56 case4SourceBlock56Keys

theorem case4SourceKeysAllPrefix58 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 58 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 57 1 case4SourceKeysAllPrefix57 case4SourceBlock57Keys

theorem case4SourceKeysAllPrefix59 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 59 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 58 1 case4SourceKeysAllPrefix58 case4SourceBlock58Keys

theorem case4SourceKeysAllPrefix60 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 60 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 59 1 case4SourceKeysAllPrefix59 case4SourceBlock59Keys

theorem case4SourceKeysAllPrefix61 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 61 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 60 1 case4SourceKeysAllPrefix60 case4SourceBlock60Keys

theorem case4SourceKeysAllPrefix62 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 62 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 61 1 case4SourceKeysAllPrefix61 case4SourceBlock61Keys

theorem case4SourceKeysAllPrefix63 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 63 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 62 1 case4SourceKeysAllPrefix62 case4SourceBlock62Keys

theorem case4SourceKeysAllPrefix64 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 64 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 63 1 case4SourceKeysAllPrefix63 case4SourceBlock63Keys

theorem case4SourceKeysAllPrefix65 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 65 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 64 1 case4SourceKeysAllPrefix64 case4SourceBlock64Keys

theorem case4SourceKeysAllPrefix66 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 66 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 65 1 case4SourceKeysAllPrefix65 case4SourceBlock65Keys

theorem case4SourceKeysAllPrefix67 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 67 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 66 1 case4SourceKeysAllPrefix66 case4SourceBlock66Keys

theorem case4SourceKeysAllPrefix68 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 68 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 67 1 case4SourceKeysAllPrefix67 case4SourceBlock67Keys

theorem case4SourceKeysAllPrefix69 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 69 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 68 1 case4SourceKeysAllPrefix68 case4SourceBlock68Keys

theorem case4SourceKeysAllPrefix70 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 70 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 69 1 case4SourceKeysAllPrefix69 case4SourceBlock69Keys

theorem case4SourceKeysAllPrefix71 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 71 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 70 1 case4SourceKeysAllPrefix70 case4SourceBlock70Keys

theorem case4SourceKeysAllPrefix72 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 72 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 71 1 case4SourceKeysAllPrefix71 case4SourceBlock71Keys

theorem case4SourceKeysAllPrefix73 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 73 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 72 1 case4SourceKeysAllPrefix72 case4SourceBlock72Keys

theorem case4SourceKeysAllPrefix74 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 74 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 73 1 case4SourceKeysAllPrefix73 case4SourceBlock73Keys

theorem case4SourceKeysAllPrefix75 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 75 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 74 1 case4SourceKeysAllPrefix74 case4SourceBlock74Keys

theorem case4SourceKeysAllPrefix76 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 76 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 75 1 case4SourceKeysAllPrefix75 case4SourceBlock75Keys

theorem case4SourceKeysAllPrefix77 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 77 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 76 1 case4SourceKeysAllPrefix76 case4SourceBlock76Keys

theorem case4SourceKeysAllPrefix78 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 78 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 77 1 case4SourceKeysAllPrefix77 case4SourceBlock77Keys

theorem case4SourceKeysAllPrefix79 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 79 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 78 1 case4SourceKeysAllPrefix78 case4SourceBlock78Keys

theorem case4SourceKeysAllPrefix80 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 80 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 79 1 case4SourceKeysAllPrefix79 case4SourceBlock79Keys

theorem case4SourceKeysAllPrefix81 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 81 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 80 1 case4SourceKeysAllPrefix80 case4SourceBlock80Keys

theorem case4SourceKeysAllPrefix82 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 82 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 81 1 case4SourceKeysAllPrefix81 case4SourceBlock81Keys

theorem case4SourceKeysAllPrefix83 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 83 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 82 1 case4SourceKeysAllPrefix82 case4SourceBlock82Keys

theorem case4SourceKeysAllPrefix84 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 84 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 83 1 case4SourceKeysAllPrefix83 case4SourceBlock83Keys

theorem case4SourceKeysAllPrefix85 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 85 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 84 1 case4SourceKeysAllPrefix84 case4SourceBlock84Keys

theorem case4SourceKeysAllPrefix86 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 86 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 85 1 case4SourceKeysAllPrefix85 case4SourceBlock85Keys

theorem case4SourceKeysAllPrefix87 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 87 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 86 1 case4SourceKeysAllPrefix86 case4SourceBlock86Keys

theorem case4SourceKeysAllPrefix88 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 88 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 87 1 case4SourceKeysAllPrefix87 case4SourceBlock87Keys

theorem case4SourceKeysAllPrefix89 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 89 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 88 1 case4SourceKeysAllPrefix88 case4SourceBlock88Keys

theorem case4SourceKeysAllPrefix90 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 90 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 89 1 case4SourceKeysAllPrefix89 case4SourceBlock89Keys

theorem case4SourceKeysAllPrefix91 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 91 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 90 1 case4SourceKeysAllPrefix90 case4SourceBlock90Keys

theorem case4SourceKeysAllPrefix92 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 92 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 91 1 case4SourceKeysAllPrefix91 case4SourceBlock91Keys

theorem case4SourceKeysAllPrefix93 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 93 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 92 1 case4SourceKeysAllPrefix92 case4SourceBlock92Keys

theorem case4SourceKeysAllPrefix94 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 94 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 93 1 case4SourceKeysAllPrefix93 case4SourceBlock93Keys

theorem case4SourceKeysAllPrefix95 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 95 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 94 1 case4SourceKeysAllPrefix94 case4SourceBlock94Keys

theorem case4SourceKeysAllPrefix96 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 96 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 95 1 case4SourceKeysAllPrefix95 case4SourceBlock95Keys

theorem case4SourceKeysAllPrefix97 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 97 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 96 1 case4SourceKeysAllPrefix96 case4SourceBlock96Keys

theorem case4SourceKeysAllPrefix98 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 98 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 97 1 case4SourceKeysAllPrefix97 case4SourceBlock97Keys

theorem case4SourceKeysAllPrefix99 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 99 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 98 1 case4SourceKeysAllPrefix98 case4SourceBlock98Keys

theorem case4SourceKeysAllPrefix100 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 100 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 99 1 case4SourceKeysAllPrefix99 case4SourceBlock99Keys

theorem case4SourceKeysAllPrefix101 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 101 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 100 1 case4SourceKeysAllPrefix100 case4SourceBlock100Keys

theorem case4SourceKeysAllPrefix102 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 102 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 101 1 case4SourceKeysAllPrefix101 case4SourceBlock101Keys

theorem case4SourceKeysAllPrefix103 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 103 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 102 1 case4SourceKeysAllPrefix102 case4SourceBlock102Keys

theorem case4SourceKeysAllPrefix104 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 104 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 103 1 case4SourceKeysAllPrefix103 case4SourceBlock103Keys

theorem case4SourceKeysAllPrefix105 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 105 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 104 1 case4SourceKeysAllPrefix104 case4SourceBlock104Keys

theorem case4SourceKeysAllPrefix106 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 106 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 105 1 case4SourceKeysAllPrefix105 case4SourceBlock105Keys

theorem case4SourceKeysAllPrefix107 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 107 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 106 1 case4SourceKeysAllPrefix106 case4SourceBlock106Keys

theorem case4SourceKeysAllPrefix108 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 108 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 107 1 case4SourceKeysAllPrefix107 case4SourceBlock107Keys

theorem case4SourceKeysAllPrefix109 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 109 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 108 1 case4SourceKeysAllPrefix108 case4SourceBlock108Keys

theorem case4SourceKeysAllPrefix110 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 110 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 109 1 case4SourceKeysAllPrefix109 case4SourceBlock109Keys

theorem case4SourceKeysAllPrefix111 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 111 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 110 1 case4SourceKeysAllPrefix110 case4SourceBlock110Keys

theorem case4SourceKeysAllPrefix112 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 112 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 111 1 case4SourceKeysAllPrefix111 case4SourceBlock111Keys

theorem case4SourceKeysAllPrefix113 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 113 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 112 1 case4SourceKeysAllPrefix112 case4SourceBlock112Keys

theorem case4SourceKeysAllPrefix114 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 114 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 113 1 case4SourceKeysAllPrefix113 case4SourceBlock113Keys

theorem case4SourceKeysAllPrefix115 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 115 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 114 1 case4SourceKeysAllPrefix114 case4SourceBlock114Keys

theorem case4SourceKeysAllPrefix116 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 116 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 115 1 case4SourceKeysAllPrefix115 case4SourceBlock115Keys

theorem case4SourceKeysAllPrefix117 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 117 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 116 1 case4SourceKeysAllPrefix116 case4SourceBlock116Keys

theorem case4SourceKeysAllPrefix118 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 118 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 117 1 case4SourceKeysAllPrefix117 case4SourceBlock117Keys

theorem case4SourceKeysAllPrefix119 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 119 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 118 1 case4SourceKeysAllPrefix118 case4SourceBlock118Keys

theorem case4SourceKeysAllPrefix120 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 120 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 119 1 case4SourceKeysAllPrefix119 case4SourceBlock119Keys

theorem case4SourceKeysAllPrefix121 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 121 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 120 1 case4SourceKeysAllPrefix120 case4SourceBlock120Keys

theorem case4SourceKeysAllPrefix122 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 122 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 121 1 case4SourceKeysAllPrefix121 case4SourceBlock121Keys

theorem case4SourceKeysAllPrefix123 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 123 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 122 1 case4SourceKeysAllPrefix122 case4SourceBlock122Keys

theorem case4SourceKeysAllPrefix124 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 124 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 123 1 case4SourceKeysAllPrefix123 case4SourceBlock123Keys

theorem case4SourceKeysAllPrefix125 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 125 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 124 1 case4SourceKeysAllPrefix124 case4SourceBlock124Keys

theorem case4SourceKeysAllPrefix126 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 126 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 125 1 case4SourceKeysAllPrefix125 case4SourceBlock125Keys

theorem case4SourceKeysAllPrefix127 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 127 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 126 1 case4SourceKeysAllPrefix126 case4SourceBlock126Keys

theorem case4SourceKeysAllPrefix128 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 128 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 127 1 case4SourceKeysAllPrefix127 case4SourceBlock127Keys

theorem case4SourceKeysAllPrefix129 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 129 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 128 1 case4SourceKeysAllPrefix128 case4SourceBlock128Keys

theorem case4SourceKeysAllPrefix130 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 130 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 129 1 case4SourceKeysAllPrefix129 case4SourceBlock129Keys

theorem case4SourceKeysAllPrefix131 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 131 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 130 1 case4SourceKeysAllPrefix130 case4SourceBlock130Keys

theorem case4SourceKeysAllPrefix132 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 132 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 131 1 case4SourceKeysAllPrefix131 case4SourceBlock131Keys

theorem case4SourceKeysAllPrefix133 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 133 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 132 1 case4SourceKeysAllPrefix132 case4SourceBlock132Keys

theorem case4SourceKeysAllPrefix134 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 134 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 133 1 case4SourceKeysAllPrefix133 case4SourceBlock133Keys

theorem case4SourceKeysAllPrefix135 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 135 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 134 1 case4SourceKeysAllPrefix134 case4SourceBlock134Keys

theorem case4SourceKeysAllPrefix136 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 136 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 135 1 case4SourceKeysAllPrefix135 case4SourceBlock135Keys

theorem case4SourceKeysAllPrefix137 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 137 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 136 1 case4SourceKeysAllPrefix136 case4SourceBlock136Keys

theorem case4SourceKeysAllPrefix138 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 138 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 137 1 case4SourceKeysAllPrefix137 case4SourceBlock137Keys

theorem case4SourceKeysAllPrefix139 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 139 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 138 1 case4SourceKeysAllPrefix138 case4SourceBlock138Keys

theorem case4SourceKeysAllPrefix140 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 140 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 139 1 case4SourceKeysAllPrefix139 case4SourceBlock139Keys

theorem case4SourceKeysAllPrefix141 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 141 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 140 1 case4SourceKeysAllPrefix140 case4SourceBlock140Keys

theorem case4SourceKeysAllPrefix142 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 142 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 141 1 case4SourceKeysAllPrefix141 case4SourceBlock141Keys

theorem case4SourceKeysAllPrefix143 :
    case4RangeCheck (case4ActualBlockKeysOK) 0 143 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 142 1 case4SourceKeysAllPrefix142 case4SourceBlock142Keys

theorem case4SourceKeysAll :
    case4RangeCheck (case4ActualBlockKeysOK) 0 144 = true :=
  case4RangeCheck_join (case4ActualBlockKeysOK) 0 143 1 case4SourceKeysAllPrefix143 case4SourceBlock143Keys

theorem case4RowBlockEq_of_mem {bi : ℕ} (hbi : bi ∈ List.range 144) :
    case4ActualRowsBlock bi = case4GenRowsBlock bi := by
  have h := case4RangeCheck_sound case4RowBlockCheck 0 144 case4SourceEnumAll bi
    (List.mem_range.mp hbi)
  exact of_decide_eq_true (by simpa only [Nat.zero_add, case4RowBlockCheck] using h)

theorem case4RowFlatMapCongr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp)]
    congr 1
    exact ih (fun x hx => h x (by simp [hx]))

theorem case4RowAtOK : case4RowAt = case4GenRows := by
  unfold case4RowAt case4GenRows
  exact case4RowFlatMapCongr (fun bi hbi => case4RowBlockEq_of_mem hbi)

theorem case4RowsAll : case4RowAt.all case4RowOk = true := by
  unfold case4RowAt
  rw [List.all_flatMap]
  change (List.range 144).all case4ActualBlockRowsOK = true
  simpa only [case4RangeCheck, Nat.zero_add] using case4SourceRowsAll

theorem case4RowAtKeysOK :
    case4RowAt.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  unfold case4RowAt
  rw [List.all_flatMap]
  change (List.range 144).all case4ActualBlockKeysOK = true
  simpa only [case4RangeCheck, Nat.zero_add] using case4SourceKeysAll

theorem case4RowChecks_of_mem {p : ℕ × Case4RowKey} (hp : p ∈ case4RowAt) :
    case4RowOk p = true := List.all_eq_true.mp case4RowsAll p hp

#print axioms case4RowAtOK
#print axioms case4RowsAll
#print axioms case4RowAtKeysOK
#print axioms case4RowChecks_of_mem

end Conjectures.Erdos.P931.FourThree
