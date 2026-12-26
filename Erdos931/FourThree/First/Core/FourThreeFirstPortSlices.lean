module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstSliceAt0 : firstRowBlockSlice 0 = firstR0 := by
  change (firstRowAt.drop 0).take 49 = firstR0
  rw [firstRDrop0]
  exact List.take_left' (l₂ := firstRTail1) firstRLen0
#print axioms firstSliceAt0

theorem firstSliceAt1 : firstRowBlockSlice 1 = firstR1 := by
  change (firstRowAt.drop 49).take 28 = firstR1
  rw [firstRDrop1]
  exact List.take_left' (l₂ := firstRTail2) firstRLen1
#print axioms firstSliceAt1

theorem firstSliceAt2 : firstRowBlockSlice 2 = firstR2 := by
  change (firstRowAt.drop 77).take 22 = firstR2
  rw [firstRDrop2]
  exact List.take_left' (l₂ := firstRTail3) firstRLen2
#print axioms firstSliceAt2

theorem firstSliceAt3 : firstRowBlockSlice 3 = firstR3 := by
  change (firstRowAt.drop 99).take 22 = firstR3
  rw [firstRDrop3]
  exact List.take_left' (l₂ := firstRTail4) firstRLen3
#print axioms firstSliceAt3

theorem firstSliceAt4 : firstRowBlockSlice 4 = firstR4 := by
  change (firstRowAt.drop 121).take 31 = firstR4
  rw [firstRDrop4]
  exact List.take_left' (l₂ := firstRTail5) firstRLen4
#print axioms firstSliceAt4

theorem firstSliceAt5 : firstRowBlockSlice 5 = firstR5 := by
  change (firstRowAt.drop 152).take 44 = firstR5
  rw [firstRDrop5]
  exact List.take_left' (l₂ := firstRTail6) firstRLen5
#print axioms firstSliceAt5

theorem firstSliceAt6 : firstRowBlockSlice 6 = firstR6 := by
  change (firstRowAt.drop 196).take 66 = firstR6
  rw [firstRDrop6]
  exact List.take_left' (l₂ := firstRTail7) firstRLen6
#print axioms firstSliceAt6

theorem firstSliceAt7 : firstRowBlockSlice 7 = firstR7 := by
  change (firstRowAt.drop 262).take 27 = firstR7
  rw [firstRDrop7]
  exact List.take_left' (l₂ := firstRTail8) firstRLen7
#print axioms firstSliceAt7

theorem firstSliceAt8 : firstRowBlockSlice 8 = firstR8 := by
  change (firstRowAt.drop 289).take 15 = firstR8
  rw [firstRDrop8]
  exact List.take_left' (l₂ := firstRTail9) firstRLen8
#print axioms firstSliceAt8

theorem firstSliceAt9 : firstRowBlockSlice 9 = firstR9 := by
  change (firstRowAt.drop 304).take 11 = firstR9
  rw [firstRDrop9]
  exact List.take_left' (l₂ := firstRTail10) firstRLen9
#print axioms firstSliceAt9

theorem firstSliceAt10 : firstRowBlockSlice 10 = firstR10 := by
  change (firstRowAt.drop 315).take 12 = firstR10
  rw [firstRDrop10]
  exact List.take_left' (l₂ := firstRTail11) firstRLen10
#print axioms firstSliceAt10

theorem firstSliceAt11 : firstRowBlockSlice 11 = firstR11 := by
  change (firstRowAt.drop 327).take 16 = firstR11
  rw [firstRDrop11]
  exact List.take_left' (l₂ := firstRTail12) firstRLen11
#print axioms firstSliceAt11

theorem firstSliceAt12 : firstRowBlockSlice 12 = firstR12 := by
  change (firstRowAt.drop 343).take 25 = firstR12
  rw [firstRDrop12]
  exact List.take_left' (l₂ := firstRTail13) firstRLen12
#print axioms firstSliceAt12

theorem firstSliceAt13 : firstRowBlockSlice 13 = firstR13 := by
  change (firstRowAt.drop 368).take 37 = firstR13
  rw [firstRDrop13]
  exact List.take_left' (l₂ := firstRTail14) firstRLen13
#print axioms firstSliceAt13

theorem firstSliceAt14 : firstRowBlockSlice 14 = firstR14 := by
  change (firstRowAt.drop 405).take 16 = firstR14
  rw [firstRDrop14]
  exact List.take_left' (l₂ := firstRTail15) firstRLen14
#print axioms firstSliceAt14

theorem firstSliceAt15 : firstRowBlockSlice 15 = firstR15 := by
  change (firstRowAt.drop 421).take 8 = firstR15
  rw [firstRDrop15]
  exact List.take_left' (l₂ := firstRTail16) firstRLen15
#print axioms firstSliceAt15

theorem firstSliceAt16 : firstRowBlockSlice 16 = firstR16 := by
  change (firstRowAt.drop 429).take 6 = firstR16
  rw [firstRDrop16]
  exact List.take_left' (l₂ := firstRTail17) firstRLen16
#print axioms firstSliceAt16

theorem firstSliceAt17 : firstRowBlockSlice 17 = firstR17 := by
  change (firstRowAt.drop 435).take 6 = firstR17
  rw [firstRDrop17]
  exact List.take_left' (l₂ := firstRTail18) firstRLen17
#print axioms firstSliceAt17

theorem firstSliceAt18 : firstRowBlockSlice 18 = firstR18 := by
  change (firstRowAt.drop 441).take 10 = firstR18
  rw [firstRDrop18]
  exact List.take_left' (l₂ := firstRTail19) firstRLen18
#print axioms firstSliceAt18

theorem firstSliceAt19 : firstRowBlockSlice 19 = firstR19 := by
  change (firstRowAt.drop 451).take 15 = firstR19
  rw [firstRDrop19]
  exact List.take_left' (l₂ := firstRTail20) firstRLen19
#print axioms firstSliceAt19

theorem firstSliceAt20 : firstRowBlockSlice 20 = firstR20 := by
  change (firstRowAt.drop 466).take 24 = firstR20
  rw [firstRDrop20]
  exact List.take_left' (l₂ := firstRTail21) firstRLen20
#print axioms firstSliceAt20

theorem firstSliceAt21 : firstRowBlockSlice 21 = firstR21 := by
  change (firstRowAt.drop 490).take 9 = firstR21
  rw [firstRDrop21]
  exact List.take_left' (l₂ := firstRTail22) firstRLen21
#print axioms firstSliceAt21

theorem firstSliceAt22 : firstRowBlockSlice 22 = firstR22 := by
  change (firstRowAt.drop 499).take 5 = firstR22
  rw [firstRDrop22]
  exact List.take_left' (l₂ := firstRTail23) firstRLen22
#print axioms firstSliceAt22

theorem firstSliceAt23 : firstRowBlockSlice 23 = firstR23 := by
  change (firstRowAt.drop 504).take 3 = firstR23
  rw [firstRDrop23]
  exact List.take_left' (l₂ := firstRTail24) firstRLen23
#print axioms firstSliceAt23

theorem firstSliceAt24 : firstRowBlockSlice 24 = firstR24 := by
  change (firstRowAt.drop 507).take 4 = firstR24
  rw [firstRDrop24]
  exact List.take_left' (l₂ := firstRTail25) firstRLen24
#print axioms firstSliceAt24

theorem firstSliceAt25 : firstRowBlockSlice 25 = firstR25 := by
  change (firstRowAt.drop 511).take 6 = firstR25
  rw [firstRDrop25]
  exact List.take_left' (l₂ := firstRTail26) firstRLen25
#print axioms firstSliceAt25

theorem firstSliceAt26 : firstRowBlockSlice 26 = firstR26 := by
  change (firstRowAt.drop 517).take 9 = firstR26
  rw [firstRDrop26]
  exact List.take_left' (l₂ := firstRTail27) firstRLen26
#print axioms firstSliceAt26

theorem firstSliceAt27 : firstRowBlockSlice 27 = firstR27 := by
  change (firstRowAt.drop 526).take 15 = firstR27
  rw [firstRDrop27]
  exact List.take_left' (l₂ := firstRTail28) firstRLen27
#print axioms firstSliceAt27

theorem firstSliceAt28 : firstRowBlockSlice 28 = firstR28 := by
  change (firstRowAt.drop 541).take 6 = firstR28
  rw [firstRDrop28]
  exact List.take_left' (l₂ := firstRTail29) firstRLen28
#print axioms firstSliceAt28

theorem firstSliceAt29 : firstRowBlockSlice 29 = firstR29 := by
  change (firstRowAt.drop 547).take 2 = firstR29
  rw [firstRDrop29]
  exact List.take_left' (l₂ := firstRTail30) firstRLen29
#print axioms firstSliceAt29

theorem firstSliceAt30 : firstRowBlockSlice 30 = firstR30 := by
  change (firstRowAt.drop 549).take 1 = firstR30
  rw [firstRDrop30]
  exact List.take_left' (l₂ := firstRTail31) firstRLen30
#print axioms firstSliceAt30

theorem firstSliceAt31 : firstRowBlockSlice 31 = firstR31 := by
  change (firstRowAt.drop 550).take 2 = firstR31
  rw [firstRDrop31]
  exact List.take_left' (l₂ := firstRTail32) firstRLen31
#print axioms firstSliceAt31

theorem firstSliceAt32 : firstRowBlockSlice 32 = firstR32 := by
  change (firstRowAt.drop 552).take 4 = firstR32
  rw [firstRDrop32]
  exact List.take_left' (l₂ := firstRTail33) firstRLen32
#print axioms firstSliceAt32

theorem firstSliceAt33 : firstRowBlockSlice 33 = firstR33 := by
  change (firstRowAt.drop 556).take 6 = firstR33
  rw [firstRDrop33]
  exact List.take_left' (l₂ := firstRTail34) firstRLen33
#print axioms firstSliceAt33

theorem firstSliceAt34 : firstRowBlockSlice 34 = firstR34 := by
  change (firstRowAt.drop 562).take 10 = firstR34
  rw [firstRDrop34]
  exact List.take_left' (l₂ := firstRTail35) firstRLen34
#print axioms firstSliceAt34

theorem firstSliceAt35 : firstRowBlockSlice 35 = firstR35 := by
  change (firstRowAt.drop 572).take 4 = firstR35
  rw [firstRDrop35]
  exact List.take_left' (l₂ := firstRTail36) firstRLen35
#print axioms firstSliceAt35

theorem firstSliceAt36 : firstRowBlockSlice 36 = firstR36 := by
  change (firstRowAt.drop 576).take 1 = firstR36
  rw [firstRDrop36]
  exact List.take_left' (l₂ := firstRTail37) firstRLen36
#print axioms firstSliceAt36

theorem firstSliceAt37 : firstRowBlockSlice 37 = firstR37 := by
  change (firstRowAt.drop 577).take 0 = firstR37
  rw [firstRDrop37]
  exact List.take_left' (l₂ := firstRTail38) firstRLen37
#print axioms firstSliceAt37

theorem firstSliceAt38 : firstRowBlockSlice 38 = firstR38 := by
  change (firstRowAt.drop 577).take 1 = firstR38
  rw [firstRDrop38]
  exact List.take_left' (l₂ := firstRTail39) firstRLen38
#print axioms firstSliceAt38

theorem firstSliceAt39 : firstRowBlockSlice 39 = firstR39 := by
  change (firstRowAt.drop 578).take 2 = firstR39
  rw [firstRDrop39]
  exact List.take_left' (l₂ := firstRTail40) firstRLen39
#print axioms firstSliceAt39

theorem firstSliceAt40 : firstRowBlockSlice 40 = firstR40 := by
  change (firstRowAt.drop 580).take 4 = firstR40
  rw [firstRDrop40]
  exact List.take_left' (l₂ := firstRTail41) firstRLen40
#print axioms firstSliceAt40

theorem firstSliceAt41 : firstRowBlockSlice 41 = firstR41 := by
  change (firstRowAt.drop 584).take 6 = firstR41
  rw [firstRDrop41]
  exact List.take_left' (l₂ := firstRTail42) firstRLen41
#print axioms firstSliceAt41

theorem firstSliceAt42 : firstRowBlockSlice 42 = firstR42 := by
  change (firstRowAt.drop 590).take 2 = firstR42
  rw [firstRDrop42]
  exact List.take_left' (l₂ := firstRTail43) firstRLen42
#print axioms firstSliceAt42

theorem firstSliceAt43 : firstRowBlockSlice 43 = firstR43 := by
  change (firstRowAt.drop 592).take 0 = firstR43
  rw [firstRDrop43]
  exact List.take_left' (l₂ := firstRTail44) firstRLen43
#print axioms firstSliceAt43

theorem firstSliceAt44 : firstRowBlockSlice 44 = firstR44 := by
  change (firstRowAt.drop 592).take 0 = firstR44
  rw [firstRDrop44]
  exact List.take_left' (l₂ := firstRTail45) firstRLen44
#print axioms firstSliceAt44

theorem firstSliceAt45 : firstRowBlockSlice 45 = firstR45 := by
  change (firstRowAt.drop 592).take 0 = firstR45
  rw [firstRDrop45]
  exact List.take_left' (l₂ := firstRTail46) firstRLen45
#print axioms firstSliceAt45

theorem firstSliceAt46 : firstRowBlockSlice 46 = firstR46 := by
  change (firstRowAt.drop 592).take 1 = firstR46
  rw [firstRDrop46]
  exact List.take_left' (l₂ := firstRTail47) firstRLen46
#print axioms firstSliceAt46

theorem firstSliceAt47 : firstRowBlockSlice 47 = firstR47 := by
  change (firstRowAt.drop 593).take 2 = firstR47
  rw [firstRDrop47]
  exact List.take_left' (l₂ := firstRTail48) firstRLen47
#print axioms firstSliceAt47

theorem firstSliceAt48 : firstRowBlockSlice 48 = firstR48 := by
  change (firstRowAt.drop 595).take 4 = firstR48
  rw [firstRDrop48]
  exact List.take_left' (l₂ := firstRTail49) firstRLen48
#print axioms firstSliceAt48

theorem firstSliceAt49 : firstRowBlockSlice 49 = firstR49 := by
  change (firstRowAt.drop 599).take 1 = firstR49
  rw [firstRDrop49]
  exact List.take_left' (l₂ := firstRTail50) firstRLen49
#print axioms firstSliceAt49

theorem firstSliceAt50 : firstRowBlockSlice 50 = firstR50 := by
  change (firstRowAt.drop 600).take 0 = firstR50
  rw [firstRDrop50]
  exact List.take_left' (l₂ := firstRTail51) firstRLen50
#print axioms firstSliceAt50

theorem firstSliceAt51 : firstRowBlockSlice 51 = firstR51 := by
  change (firstRowAt.drop 600).take 0 = firstR51
  rw [firstRDrop51]
  exact List.take_left' (l₂ := firstRTail52) firstRLen51
#print axioms firstSliceAt51

theorem firstSliceAt52 : firstRowBlockSlice 52 = firstR52 := by
  change (firstRowAt.drop 600).take 0 = firstR52
  rw [firstRDrop52]
  exact List.take_left' (l₂ := firstRTail53) firstRLen52
#print axioms firstSliceAt52

theorem firstSliceAt53 : firstRowBlockSlice 53 = firstR53 := by
  change (firstRowAt.drop 600).take 0 = firstR53
  rw [firstRDrop53]
  exact List.take_left' (l₂ := firstRTail54) firstRLen53
#print axioms firstSliceAt53

theorem firstSliceAt54 : firstRowBlockSlice 54 = firstR54 := by
  change (firstRowAt.drop 600).take 1 = firstR54
  rw [firstRDrop54]
  exact List.take_left' (l₂ := firstRTail55) firstRLen54
#print axioms firstSliceAt54

theorem firstSliceAt55 : firstRowBlockSlice 55 = firstR55 := by
  change (firstRowAt.drop 601).take 2 = firstR55
  rw [firstRDrop55]
  exact List.take_left' (l₂ := firstRTail56) firstRLen55
#print axioms firstSliceAt55

theorem firstSliceAt56 : firstRowBlockSlice 56 = firstR56 := by
  change (firstRowAt.drop 603).take 0 = firstR56
  rw [firstRDrop56]
  exact List.take_left' (l₂ := firstRTail57) firstRLen56
#print axioms firstSliceAt56

theorem firstSliceAt57 : firstRowBlockSlice 57 = firstR57 := by
  change (firstRowAt.drop 603).take 0 = firstR57
  rw [firstRDrop57]
  exact List.take_left' (l₂ := firstRTail58) firstRLen57
#print axioms firstSliceAt57

theorem firstSliceAt58 : firstRowBlockSlice 58 = firstR58 := by
  change (firstRowAt.drop 603).take 0 = firstR58
  rw [firstRDrop58]
  exact List.take_left' (l₂ := firstRTail59) firstRLen58
#print axioms firstSliceAt58

theorem firstSliceAt59 : firstRowBlockSlice 59 = firstR59 := by
  change (firstRowAt.drop 603).take 0 = firstR59
  rw [firstRDrop59]
  exact List.take_left' (l₂ := firstRTail60) firstRLen59
#print axioms firstSliceAt59

theorem firstSliceAt60 : firstRowBlockSlice 60 = firstR60 := by
  change (firstRowAt.drop 603).take 0 = firstR60
  rw [firstRDrop60]
  exact List.take_left' (l₂ := firstRTail61) firstRLen60
#print axioms firstSliceAt60

theorem firstSliceAt61 : firstRowBlockSlice 61 = firstR61 := by
  change (firstRowAt.drop 603).take 0 = firstR61
  rw [firstRDrop61]
  exact List.take_left' (l₂ := firstRTail62) firstRLen61
#print axioms firstSliceAt61

theorem firstSliceAt62 : firstRowBlockSlice 62 = firstR62 := by
  change (firstRowAt.drop 603).take 1 = firstR62
  rw [firstRDrop62]
  exact List.take_left' (l₂ := firstRTail63) firstRLen62
#print axioms firstSliceAt62

theorem firstSliceAt63 : firstRowBlockSlice 63 = firstR63 := by
  change (firstRowAt.drop 604).take 49 = firstR63
  rw [firstRDrop63]
  exact List.take_left' (l₂ := firstRTail64) firstRLen63
#print axioms firstSliceAt63

theorem firstSliceAt64 : firstRowBlockSlice 64 = firstR64 := by
  change (firstRowAt.drop 653).take 28 = firstR64
  rw [firstRDrop64]
  exact List.take_left' (l₂ := firstRTail65) firstRLen64
#print axioms firstSliceAt64

theorem firstSliceAt65 : firstRowBlockSlice 65 = firstR65 := by
  change (firstRowAt.drop 681).take 22 = firstR65
  rw [firstRDrop65]
  exact List.take_left' (l₂ := firstRTail66) firstRLen65
#print axioms firstSliceAt65

theorem firstSliceAt66 : firstRowBlockSlice 66 = firstR66 := by
  change (firstRowAt.drop 703).take 22 = firstR66
  rw [firstRDrop66]
  exact List.take_left' (l₂ := firstRTail67) firstRLen66
#print axioms firstSliceAt66

theorem firstSliceAt67 : firstRowBlockSlice 67 = firstR67 := by
  change (firstRowAt.drop 725).take 31 = firstR67
  rw [firstRDrop67]
  exact List.take_left' (l₂ := firstRTail68) firstRLen67
#print axioms firstSliceAt67

theorem firstSliceAt68 : firstRowBlockSlice 68 = firstR68 := by
  change (firstRowAt.drop 756).take 44 = firstR68
  rw [firstRDrop68]
  exact List.take_left' (l₂ := firstRTail69) firstRLen68
#print axioms firstSliceAt68

theorem firstSliceAt69 : firstRowBlockSlice 69 = firstR69 := by
  change (firstRowAt.drop 800).take 66 = firstR69
  rw [firstRDrop69]
  exact List.take_left' (l₂ := firstRTail70) firstRLen69
#print axioms firstSliceAt69

theorem firstSliceAt70 : firstRowBlockSlice 70 = firstR70 := by
  change (firstRowAt.drop 866).take 27 = firstR70
  rw [firstRDrop70]
  exact List.take_left' (l₂ := firstRTail71) firstRLen70
#print axioms firstSliceAt70

theorem firstSliceAt71 : firstRowBlockSlice 71 = firstR71 := by
  change (firstRowAt.drop 893).take 15 = firstR71
  rw [firstRDrop71]
  exact List.take_left' (l₂ := firstRTail72) firstRLen71
#print axioms firstSliceAt71

theorem firstSliceAt72 : firstRowBlockSlice 72 = firstR72 := by
  change (firstRowAt.drop 908).take 11 = firstR72
  rw [firstRDrop72]
  exact List.take_left' (l₂ := firstRTail73) firstRLen72
#print axioms firstSliceAt72

theorem firstSliceAt73 : firstRowBlockSlice 73 = firstR73 := by
  change (firstRowAt.drop 919).take 12 = firstR73
  rw [firstRDrop73]
  exact List.take_left' (l₂ := firstRTail74) firstRLen73
#print axioms firstSliceAt73

theorem firstSliceAt74 : firstRowBlockSlice 74 = firstR74 := by
  change (firstRowAt.drop 931).take 16 = firstR74
  rw [firstRDrop74]
  exact List.take_left' (l₂ := firstRTail75) firstRLen74
#print axioms firstSliceAt74

theorem firstSliceAt75 : firstRowBlockSlice 75 = firstR75 := by
  change (firstRowAt.drop 947).take 25 = firstR75
  rw [firstRDrop75]
  exact List.take_left' (l₂ := firstRTail76) firstRLen75
#print axioms firstSliceAt75

theorem firstSliceAt76 : firstRowBlockSlice 76 = firstR76 := by
  change (firstRowAt.drop 972).take 37 = firstR76
  rw [firstRDrop76]
  exact List.take_left' (l₂ := firstRTail77) firstRLen76
#print axioms firstSliceAt76

theorem firstSliceAt77 : firstRowBlockSlice 77 = firstR77 := by
  change (firstRowAt.drop 1009).take 16 = firstR77
  rw [firstRDrop77]
  exact List.take_left' (l₂ := firstRTail78) firstRLen77
#print axioms firstSliceAt77

theorem firstSliceAt78 : firstRowBlockSlice 78 = firstR78 := by
  change (firstRowAt.drop 1025).take 8 = firstR78
  rw [firstRDrop78]
  exact List.take_left' (l₂ := firstRTail79) firstRLen78
#print axioms firstSliceAt78

theorem firstSliceAt79 : firstRowBlockSlice 79 = firstR79 := by
  change (firstRowAt.drop 1033).take 6 = firstR79
  rw [firstRDrop79]
  exact List.take_left' (l₂ := firstRTail80) firstRLen79
#print axioms firstSliceAt79

theorem firstSliceAt80 : firstRowBlockSlice 80 = firstR80 := by
  change (firstRowAt.drop 1039).take 6 = firstR80
  rw [firstRDrop80]
  exact List.take_left' (l₂ := firstRTail81) firstRLen80
#print axioms firstSliceAt80

theorem firstSliceAt81 : firstRowBlockSlice 81 = firstR81 := by
  change (firstRowAt.drop 1045).take 10 = firstR81
  rw [firstRDrop81]
  exact List.take_left' (l₂ := firstRTail82) firstRLen81
#print axioms firstSliceAt81

theorem firstSliceAt82 : firstRowBlockSlice 82 = firstR82 := by
  change (firstRowAt.drop 1055).take 15 = firstR82
  rw [firstRDrop82]
  exact List.take_left' (l₂ := firstRTail83) firstRLen82
#print axioms firstSliceAt82

theorem firstSliceAt83 : firstRowBlockSlice 83 = firstR83 := by
  change (firstRowAt.drop 1070).take 24 = firstR83
  rw [firstRDrop83]
  exact List.take_left' (l₂ := firstRTail84) firstRLen83
#print axioms firstSliceAt83

theorem firstSliceAt84 : firstRowBlockSlice 84 = firstR84 := by
  change (firstRowAt.drop 1094).take 9 = firstR84
  rw [firstRDrop84]
  exact List.take_left' (l₂ := firstRTail85) firstRLen84
#print axioms firstSliceAt84

theorem firstSliceAt85 : firstRowBlockSlice 85 = firstR85 := by
  change (firstRowAt.drop 1103).take 5 = firstR85
  rw [firstRDrop85]
  exact List.take_left' (l₂ := firstRTail86) firstRLen85
#print axioms firstSliceAt85

theorem firstSliceAt86 : firstRowBlockSlice 86 = firstR86 := by
  change (firstRowAt.drop 1108).take 3 = firstR86
  rw [firstRDrop86]
  exact List.take_left' (l₂ := firstRTail87) firstRLen86
#print axioms firstSliceAt86

theorem firstSliceAt87 : firstRowBlockSlice 87 = firstR87 := by
  change (firstRowAt.drop 1111).take 4 = firstR87
  rw [firstRDrop87]
  exact List.take_left' (l₂ := firstRTail88) firstRLen87
#print axioms firstSliceAt87

theorem firstSliceAt88 : firstRowBlockSlice 88 = firstR88 := by
  change (firstRowAt.drop 1115).take 6 = firstR88
  rw [firstRDrop88]
  exact List.take_left' (l₂ := firstRTail89) firstRLen88
#print axioms firstSliceAt88

theorem firstSliceAt89 : firstRowBlockSlice 89 = firstR89 := by
  change (firstRowAt.drop 1121).take 9 = firstR89
  rw [firstRDrop89]
  exact List.take_left' (l₂ := firstRTail90) firstRLen89
#print axioms firstSliceAt89

theorem firstSliceAt90 : firstRowBlockSlice 90 = firstR90 := by
  change (firstRowAt.drop 1130).take 15 = firstR90
  rw [firstRDrop90]
  exact List.take_left' (l₂ := firstRTail91) firstRLen90
#print axioms firstSliceAt90

theorem firstSliceAt91 : firstRowBlockSlice 91 = firstR91 := by
  change (firstRowAt.drop 1145).take 6 = firstR91
  rw [firstRDrop91]
  exact List.take_left' (l₂ := firstRTail92) firstRLen91
#print axioms firstSliceAt91

theorem firstSliceAt92 : firstRowBlockSlice 92 = firstR92 := by
  change (firstRowAt.drop 1151).take 2 = firstR92
  rw [firstRDrop92]
  exact List.take_left' (l₂ := firstRTail93) firstRLen92
#print axioms firstSliceAt92

theorem firstSliceAt93 : firstRowBlockSlice 93 = firstR93 := by
  change (firstRowAt.drop 1153).take 1 = firstR93
  rw [firstRDrop93]
  exact List.take_left' (l₂ := firstRTail94) firstRLen93
#print axioms firstSliceAt93

theorem firstSliceAt94 : firstRowBlockSlice 94 = firstR94 := by
  change (firstRowAt.drop 1154).take 2 = firstR94
  rw [firstRDrop94]
  exact List.take_left' (l₂ := firstRTail95) firstRLen94
#print axioms firstSliceAt94

theorem firstSliceAt95 : firstRowBlockSlice 95 = firstR95 := by
  change (firstRowAt.drop 1156).take 4 = firstR95
  rw [firstRDrop95]
  exact List.take_left' (l₂ := firstRTail96) firstRLen95
#print axioms firstSliceAt95

theorem firstSliceAt96 : firstRowBlockSlice 96 = firstR96 := by
  change (firstRowAt.drop 1160).take 6 = firstR96
  rw [firstRDrop96]
  exact List.take_left' (l₂ := firstRTail97) firstRLen96
#print axioms firstSliceAt96

theorem firstSliceAt97 : firstRowBlockSlice 97 = firstR97 := by
  change (firstRowAt.drop 1166).take 10 = firstR97
  rw [firstRDrop97]
  exact List.take_left' (l₂ := firstRTail98) firstRLen97
#print axioms firstSliceAt97

theorem firstSliceAt98 : firstRowBlockSlice 98 = firstR98 := by
  change (firstRowAt.drop 1176).take 4 = firstR98
  rw [firstRDrop98]
  exact List.take_left' (l₂ := firstRTail99) firstRLen98
#print axioms firstSliceAt98

theorem firstSliceAt99 : firstRowBlockSlice 99 = firstR99 := by
  change (firstRowAt.drop 1180).take 1 = firstR99
  rw [firstRDrop99]
  exact List.take_left' (l₂ := firstRTail100) firstRLen99
#print axioms firstSliceAt99

theorem firstSliceAt100 : firstRowBlockSlice 100 = firstR100 := by
  change (firstRowAt.drop 1181).take 0 = firstR100
  rw [firstRDrop100]
  exact List.take_left' (l₂ := firstRTail101) firstRLen100
#print axioms firstSliceAt100

theorem firstSliceAt101 : firstRowBlockSlice 101 = firstR101 := by
  change (firstRowAt.drop 1181).take 1 = firstR101
  rw [firstRDrop101]
  exact List.take_left' (l₂ := firstRTail102) firstRLen101
#print axioms firstSliceAt101

theorem firstSliceAt102 : firstRowBlockSlice 102 = firstR102 := by
  change (firstRowAt.drop 1182).take 2 = firstR102
  rw [firstRDrop102]
  exact List.take_left' (l₂ := firstRTail103) firstRLen102
#print axioms firstSliceAt102

theorem firstSliceAt103 : firstRowBlockSlice 103 = firstR103 := by
  change (firstRowAt.drop 1184).take 4 = firstR103
  rw [firstRDrop103]
  exact List.take_left' (l₂ := firstRTail104) firstRLen103
#print axioms firstSliceAt103

theorem firstSliceAt104 : firstRowBlockSlice 104 = firstR104 := by
  change (firstRowAt.drop 1188).take 6 = firstR104
  rw [firstRDrop104]
  exact List.take_left' (l₂ := firstRTail105) firstRLen104
#print axioms firstSliceAt104

theorem firstSliceAt105 : firstRowBlockSlice 105 = firstR105 := by
  change (firstRowAt.drop 1194).take 2 = firstR105
  rw [firstRDrop105]
  exact List.take_left' (l₂ := firstRTail106) firstRLen105
#print axioms firstSliceAt105

theorem firstSliceAt106 : firstRowBlockSlice 106 = firstR106 := by
  change (firstRowAt.drop 1196).take 0 = firstR106
  rw [firstRDrop106]
  exact List.take_left' (l₂ := firstRTail107) firstRLen106
#print axioms firstSliceAt106

theorem firstSliceAt107 : firstRowBlockSlice 107 = firstR107 := by
  change (firstRowAt.drop 1196).take 0 = firstR107
  rw [firstRDrop107]
  exact List.take_left' (l₂ := firstRTail108) firstRLen107
#print axioms firstSliceAt107

theorem firstSliceAt108 : firstRowBlockSlice 108 = firstR108 := by
  change (firstRowAt.drop 1196).take 0 = firstR108
  rw [firstRDrop108]
  exact List.take_left' (l₂ := firstRTail109) firstRLen108
#print axioms firstSliceAt108

theorem firstSliceAt109 : firstRowBlockSlice 109 = firstR109 := by
  change (firstRowAt.drop 1196).take 1 = firstR109
  rw [firstRDrop109]
  exact List.take_left' (l₂ := firstRTail110) firstRLen109
#print axioms firstSliceAt109

theorem firstSliceAt110 : firstRowBlockSlice 110 = firstR110 := by
  change (firstRowAt.drop 1197).take 2 = firstR110
  rw [firstRDrop110]
  exact List.take_left' (l₂ := firstRTail111) firstRLen110
#print axioms firstSliceAt110

theorem firstSliceAt111 : firstRowBlockSlice 111 = firstR111 := by
  change (firstRowAt.drop 1199).take 4 = firstR111
  rw [firstRDrop111]
  exact List.take_left' (l₂ := firstRTail112) firstRLen111
#print axioms firstSliceAt111

theorem firstSliceAt112 : firstRowBlockSlice 112 = firstR112 := by
  change (firstRowAt.drop 1203).take 1 = firstR112
  rw [firstRDrop112]
  exact List.take_left' (l₂ := firstRTail113) firstRLen112
#print axioms firstSliceAt112

theorem firstSliceAt113 : firstRowBlockSlice 113 = firstR113 := by
  change (firstRowAt.drop 1204).take 0 = firstR113
  rw [firstRDrop113]
  exact List.take_left' (l₂ := firstRTail114) firstRLen113
#print axioms firstSliceAt113

theorem firstSliceAt114 : firstRowBlockSlice 114 = firstR114 := by
  change (firstRowAt.drop 1204).take 0 = firstR114
  rw [firstRDrop114]
  exact List.take_left' (l₂ := firstRTail115) firstRLen114
#print axioms firstSliceAt114

theorem firstSliceAt115 : firstRowBlockSlice 115 = firstR115 := by
  change (firstRowAt.drop 1204).take 0 = firstR115
  rw [firstRDrop115]
  exact List.take_left' (l₂ := firstRTail116) firstRLen115
#print axioms firstSliceAt115

theorem firstSliceAt116 : firstRowBlockSlice 116 = firstR116 := by
  change (firstRowAt.drop 1204).take 0 = firstR116
  rw [firstRDrop116]
  exact List.take_left' (l₂ := firstRTail117) firstRLen116
#print axioms firstSliceAt116

theorem firstSliceAt117 : firstRowBlockSlice 117 = firstR117 := by
  change (firstRowAt.drop 1204).take 1 = firstR117
  rw [firstRDrop117]
  exact List.take_left' (l₂ := firstRTail118) firstRLen117
#print axioms firstSliceAt117

theorem firstSliceAt118 : firstRowBlockSlice 118 = firstR118 := by
  change (firstRowAt.drop 1205).take 2 = firstR118
  rw [firstRDrop118]
  exact List.take_left' (l₂ := firstRTail119) firstRLen118
#print axioms firstSliceAt118

theorem firstSliceAt119 : firstRowBlockSlice 119 = firstR119 := by
  change (firstRowAt.drop 1207).take 0 = firstR119
  rw [firstRDrop119]
  exact List.take_left' (l₂ := firstRTail120) firstRLen119
#print axioms firstSliceAt119

theorem firstSliceAt120 : firstRowBlockSlice 120 = firstR120 := by
  change (firstRowAt.drop 1207).take 0 = firstR120
  rw [firstRDrop120]
  exact List.take_left' (l₂ := firstRTail121) firstRLen120
#print axioms firstSliceAt120

theorem firstSliceAt121 : firstRowBlockSlice 121 = firstR121 := by
  change (firstRowAt.drop 1207).take 0 = firstR121
  rw [firstRDrop121]
  exact List.take_left' (l₂ := firstRTail122) firstRLen121
#print axioms firstSliceAt121

theorem firstSliceAt122 : firstRowBlockSlice 122 = firstR122 := by
  change (firstRowAt.drop 1207).take 0 = firstR122
  rw [firstRDrop122]
  exact List.take_left' (l₂ := firstRTail123) firstRLen122
#print axioms firstSliceAt122

theorem firstSliceAt123 : firstRowBlockSlice 123 = firstR123 := by
  change (firstRowAt.drop 1207).take 0 = firstR123
  rw [firstRDrop123]
  exact List.take_left' (l₂ := firstRTail124) firstRLen123
#print axioms firstSliceAt123

theorem firstSliceAt124 : firstRowBlockSlice 124 = firstR124 := by
  change (firstRowAt.drop 1207).take 0 = firstR124
  rw [firstRDrop124]
  exact List.take_left' (l₂ := firstRTail125) firstRLen124
#print axioms firstSliceAt124

theorem firstSliceAt125 : firstRowBlockSlice 125 = firstR125 := by
  change (firstRowAt.drop 1207).take 1 = firstR125
  rw [firstRDrop125]
  exact List.take_left' (l₂ := firstRTail126) firstRLen125
#print axioms firstSliceAt125

theorem firstPortCover0 : (List.range 0).flatMap firstRowBlockSlice ++ firstRTail0 = firstRowAt := rfl
#print axioms firstPortCover0

theorem firstPortCover1 : (List.range 1).flatMap firstRowBlockSlice ++ firstRTail1 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR0 firstRTail1 0 firstPortCover0 firstSliceAt0
#print axioms firstPortCover1

theorem firstPortCover2 : (List.range 2).flatMap firstRowBlockSlice ++ firstRTail2 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR1 firstRTail2 1 firstPortCover1 firstSliceAt1
#print axioms firstPortCover2

theorem firstPortCover3 : (List.range 3).flatMap firstRowBlockSlice ++ firstRTail3 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR2 firstRTail3 2 firstPortCover2 firstSliceAt2
#print axioms firstPortCover3

theorem firstPortCover4 : (List.range 4).flatMap firstRowBlockSlice ++ firstRTail4 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR3 firstRTail4 3 firstPortCover3 firstSliceAt3
#print axioms firstPortCover4

theorem firstPortCover5 : (List.range 5).flatMap firstRowBlockSlice ++ firstRTail5 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR4 firstRTail5 4 firstPortCover4 firstSliceAt4
#print axioms firstPortCover5

theorem firstPortCover6 : (List.range 6).flatMap firstRowBlockSlice ++ firstRTail6 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR5 firstRTail6 5 firstPortCover5 firstSliceAt5
#print axioms firstPortCover6

theorem firstPortCover7 : (List.range 7).flatMap firstRowBlockSlice ++ firstRTail7 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR6 firstRTail7 6 firstPortCover6 firstSliceAt6
#print axioms firstPortCover7

theorem firstPortCover8 : (List.range 8).flatMap firstRowBlockSlice ++ firstRTail8 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR7 firstRTail8 7 firstPortCover7 firstSliceAt7
#print axioms firstPortCover8

theorem firstPortCover9 : (List.range 9).flatMap firstRowBlockSlice ++ firstRTail9 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR8 firstRTail9 8 firstPortCover8 firstSliceAt8
#print axioms firstPortCover9

theorem firstPortCover10 : (List.range 10).flatMap firstRowBlockSlice ++ firstRTail10 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR9 firstRTail10 9 firstPortCover9 firstSliceAt9
#print axioms firstPortCover10

theorem firstPortCover11 : (List.range 11).flatMap firstRowBlockSlice ++ firstRTail11 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR10 firstRTail11 10 firstPortCover10 firstSliceAt10
#print axioms firstPortCover11

theorem firstPortCover12 : (List.range 12).flatMap firstRowBlockSlice ++ firstRTail12 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR11 firstRTail12 11 firstPortCover11 firstSliceAt11
#print axioms firstPortCover12

theorem firstPortCover13 : (List.range 13).flatMap firstRowBlockSlice ++ firstRTail13 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR12 firstRTail13 12 firstPortCover12 firstSliceAt12
#print axioms firstPortCover13

theorem firstPortCover14 : (List.range 14).flatMap firstRowBlockSlice ++ firstRTail14 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR13 firstRTail14 13 firstPortCover13 firstSliceAt13
#print axioms firstPortCover14

theorem firstPortCover15 : (List.range 15).flatMap firstRowBlockSlice ++ firstRTail15 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR14 firstRTail15 14 firstPortCover14 firstSliceAt14
#print axioms firstPortCover15

theorem firstPortCover16 : (List.range 16).flatMap firstRowBlockSlice ++ firstRTail16 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR15 firstRTail16 15 firstPortCover15 firstSliceAt15
#print axioms firstPortCover16

theorem firstPortCover17 : (List.range 17).flatMap firstRowBlockSlice ++ firstRTail17 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR16 firstRTail17 16 firstPortCover16 firstSliceAt16
#print axioms firstPortCover17

theorem firstPortCover18 : (List.range 18).flatMap firstRowBlockSlice ++ firstRTail18 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR17 firstRTail18 17 firstPortCover17 firstSliceAt17
#print axioms firstPortCover18

theorem firstPortCover19 : (List.range 19).flatMap firstRowBlockSlice ++ firstRTail19 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR18 firstRTail19 18 firstPortCover18 firstSliceAt18
#print axioms firstPortCover19

theorem firstPortCover20 : (List.range 20).flatMap firstRowBlockSlice ++ firstRTail20 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR19 firstRTail20 19 firstPortCover19 firstSliceAt19
#print axioms firstPortCover20

theorem firstPortCover21 : (List.range 21).flatMap firstRowBlockSlice ++ firstRTail21 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR20 firstRTail21 20 firstPortCover20 firstSliceAt20
#print axioms firstPortCover21

theorem firstPortCover22 : (List.range 22).flatMap firstRowBlockSlice ++ firstRTail22 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR21 firstRTail22 21 firstPortCover21 firstSliceAt21
#print axioms firstPortCover22

theorem firstPortCover23 : (List.range 23).flatMap firstRowBlockSlice ++ firstRTail23 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR22 firstRTail23 22 firstPortCover22 firstSliceAt22
#print axioms firstPortCover23

theorem firstPortCover24 : (List.range 24).flatMap firstRowBlockSlice ++ firstRTail24 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR23 firstRTail24 23 firstPortCover23 firstSliceAt23
#print axioms firstPortCover24

theorem firstPortCover25 : (List.range 25).flatMap firstRowBlockSlice ++ firstRTail25 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR24 firstRTail25 24 firstPortCover24 firstSliceAt24
#print axioms firstPortCover25

theorem firstPortCover26 : (List.range 26).flatMap firstRowBlockSlice ++ firstRTail26 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR25 firstRTail26 25 firstPortCover25 firstSliceAt25
#print axioms firstPortCover26

theorem firstPortCover27 : (List.range 27).flatMap firstRowBlockSlice ++ firstRTail27 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR26 firstRTail27 26 firstPortCover26 firstSliceAt26
#print axioms firstPortCover27

theorem firstPortCover28 : (List.range 28).flatMap firstRowBlockSlice ++ firstRTail28 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR27 firstRTail28 27 firstPortCover27 firstSliceAt27
#print axioms firstPortCover28

theorem firstPortCover29 : (List.range 29).flatMap firstRowBlockSlice ++ firstRTail29 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR28 firstRTail29 28 firstPortCover28 firstSliceAt28
#print axioms firstPortCover29

theorem firstPortCover30 : (List.range 30).flatMap firstRowBlockSlice ++ firstRTail30 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR29 firstRTail30 29 firstPortCover29 firstSliceAt29
#print axioms firstPortCover30

theorem firstPortCover31 : (List.range 31).flatMap firstRowBlockSlice ++ firstRTail31 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR30 firstRTail31 30 firstPortCover30 firstSliceAt30
#print axioms firstPortCover31

theorem firstPortCover32 : (List.range 32).flatMap firstRowBlockSlice ++ firstRTail32 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR31 firstRTail32 31 firstPortCover31 firstSliceAt31
#print axioms firstPortCover32

theorem firstPortCover33 : (List.range 33).flatMap firstRowBlockSlice ++ firstRTail33 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR32 firstRTail33 32 firstPortCover32 firstSliceAt32
#print axioms firstPortCover33

theorem firstPortCover34 : (List.range 34).flatMap firstRowBlockSlice ++ firstRTail34 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR33 firstRTail34 33 firstPortCover33 firstSliceAt33
#print axioms firstPortCover34

theorem firstPortCover35 : (List.range 35).flatMap firstRowBlockSlice ++ firstRTail35 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR34 firstRTail35 34 firstPortCover34 firstSliceAt34
#print axioms firstPortCover35

theorem firstPortCover36 : (List.range 36).flatMap firstRowBlockSlice ++ firstRTail36 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR35 firstRTail36 35 firstPortCover35 firstSliceAt35
#print axioms firstPortCover36

theorem firstPortCover37 : (List.range 37).flatMap firstRowBlockSlice ++ firstRTail37 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR36 firstRTail37 36 firstPortCover36 firstSliceAt36
#print axioms firstPortCover37

theorem firstPortCover38 : (List.range 38).flatMap firstRowBlockSlice ++ firstRTail38 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR37 firstRTail38 37 firstPortCover37 firstSliceAt37
#print axioms firstPortCover38

theorem firstPortCover39 : (List.range 39).flatMap firstRowBlockSlice ++ firstRTail39 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR38 firstRTail39 38 firstPortCover38 firstSliceAt38
#print axioms firstPortCover39

theorem firstPortCover40 : (List.range 40).flatMap firstRowBlockSlice ++ firstRTail40 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR39 firstRTail40 39 firstPortCover39 firstSliceAt39
#print axioms firstPortCover40

theorem firstPortCover41 : (List.range 41).flatMap firstRowBlockSlice ++ firstRTail41 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR40 firstRTail41 40 firstPortCover40 firstSliceAt40
#print axioms firstPortCover41

theorem firstPortCover42 : (List.range 42).flatMap firstRowBlockSlice ++ firstRTail42 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR41 firstRTail42 41 firstPortCover41 firstSliceAt41
#print axioms firstPortCover42

theorem firstPortCover43 : (List.range 43).flatMap firstRowBlockSlice ++ firstRTail43 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR42 firstRTail43 42 firstPortCover42 firstSliceAt42
#print axioms firstPortCover43

theorem firstPortCover44 : (List.range 44).flatMap firstRowBlockSlice ++ firstRTail44 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR43 firstRTail44 43 firstPortCover43 firstSliceAt43
#print axioms firstPortCover44

theorem firstPortCover45 : (List.range 45).flatMap firstRowBlockSlice ++ firstRTail45 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR44 firstRTail45 44 firstPortCover44 firstSliceAt44
#print axioms firstPortCover45

theorem firstPortCover46 : (List.range 46).flatMap firstRowBlockSlice ++ firstRTail46 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR45 firstRTail46 45 firstPortCover45 firstSliceAt45
#print axioms firstPortCover46

theorem firstPortCover47 : (List.range 47).flatMap firstRowBlockSlice ++ firstRTail47 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR46 firstRTail47 46 firstPortCover46 firstSliceAt46
#print axioms firstPortCover47

theorem firstPortCover48 : (List.range 48).flatMap firstRowBlockSlice ++ firstRTail48 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR47 firstRTail48 47 firstPortCover47 firstSliceAt47
#print axioms firstPortCover48

theorem firstPortCover49 : (List.range 49).flatMap firstRowBlockSlice ++ firstRTail49 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR48 firstRTail49 48 firstPortCover48 firstSliceAt48
#print axioms firstPortCover49

theorem firstPortCover50 : (List.range 50).flatMap firstRowBlockSlice ++ firstRTail50 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR49 firstRTail50 49 firstPortCover49 firstSliceAt49
#print axioms firstPortCover50

theorem firstPortCover51 : (List.range 51).flatMap firstRowBlockSlice ++ firstRTail51 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR50 firstRTail51 50 firstPortCover50 firstSliceAt50
#print axioms firstPortCover51

theorem firstPortCover52 : (List.range 52).flatMap firstRowBlockSlice ++ firstRTail52 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR51 firstRTail52 51 firstPortCover51 firstSliceAt51
#print axioms firstPortCover52

theorem firstPortCover53 : (List.range 53).flatMap firstRowBlockSlice ++ firstRTail53 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR52 firstRTail53 52 firstPortCover52 firstSliceAt52
#print axioms firstPortCover53

theorem firstPortCover54 : (List.range 54).flatMap firstRowBlockSlice ++ firstRTail54 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR53 firstRTail54 53 firstPortCover53 firstSliceAt53
#print axioms firstPortCover54

theorem firstPortCover55 : (List.range 55).flatMap firstRowBlockSlice ++ firstRTail55 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR54 firstRTail55 54 firstPortCover54 firstSliceAt54
#print axioms firstPortCover55

theorem firstPortCover56 : (List.range 56).flatMap firstRowBlockSlice ++ firstRTail56 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR55 firstRTail56 55 firstPortCover55 firstSliceAt55
#print axioms firstPortCover56

theorem firstPortCover57 : (List.range 57).flatMap firstRowBlockSlice ++ firstRTail57 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR56 firstRTail57 56 firstPortCover56 firstSliceAt56
#print axioms firstPortCover57

theorem firstPortCover58 : (List.range 58).flatMap firstRowBlockSlice ++ firstRTail58 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR57 firstRTail58 57 firstPortCover57 firstSliceAt57
#print axioms firstPortCover58

theorem firstPortCover59 : (List.range 59).flatMap firstRowBlockSlice ++ firstRTail59 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR58 firstRTail59 58 firstPortCover58 firstSliceAt58
#print axioms firstPortCover59

theorem firstPortCover60 : (List.range 60).flatMap firstRowBlockSlice ++ firstRTail60 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR59 firstRTail60 59 firstPortCover59 firstSliceAt59
#print axioms firstPortCover60

theorem firstPortCover61 : (List.range 61).flatMap firstRowBlockSlice ++ firstRTail61 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR60 firstRTail61 60 firstPortCover60 firstSliceAt60
#print axioms firstPortCover61

theorem firstPortCover62 : (List.range 62).flatMap firstRowBlockSlice ++ firstRTail62 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR61 firstRTail62 61 firstPortCover61 firstSliceAt61
#print axioms firstPortCover62

theorem firstPortCover63 : (List.range 63).flatMap firstRowBlockSlice ++ firstRTail63 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR62 firstRTail63 62 firstPortCover62 firstSliceAt62
#print axioms firstPortCover63

theorem firstPortCover64 : (List.range 64).flatMap firstRowBlockSlice ++ firstRTail64 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR63 firstRTail64 63 firstPortCover63 firstSliceAt63
#print axioms firstPortCover64

theorem firstPortCover65 : (List.range 65).flatMap firstRowBlockSlice ++ firstRTail65 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR64 firstRTail65 64 firstPortCover64 firstSliceAt64
#print axioms firstPortCover65

theorem firstPortCover66 : (List.range 66).flatMap firstRowBlockSlice ++ firstRTail66 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR65 firstRTail66 65 firstPortCover65 firstSliceAt65
#print axioms firstPortCover66

theorem firstPortCover67 : (List.range 67).flatMap firstRowBlockSlice ++ firstRTail67 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR66 firstRTail67 66 firstPortCover66 firstSliceAt66
#print axioms firstPortCover67

theorem firstPortCover68 : (List.range 68).flatMap firstRowBlockSlice ++ firstRTail68 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR67 firstRTail68 67 firstPortCover67 firstSliceAt67
#print axioms firstPortCover68

theorem firstPortCover69 : (List.range 69).flatMap firstRowBlockSlice ++ firstRTail69 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR68 firstRTail69 68 firstPortCover68 firstSliceAt68
#print axioms firstPortCover69

theorem firstPortCover70 : (List.range 70).flatMap firstRowBlockSlice ++ firstRTail70 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR69 firstRTail70 69 firstPortCover69 firstSliceAt69
#print axioms firstPortCover70

theorem firstPortCover71 : (List.range 71).flatMap firstRowBlockSlice ++ firstRTail71 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR70 firstRTail71 70 firstPortCover70 firstSliceAt70
#print axioms firstPortCover71

theorem firstPortCover72 : (List.range 72).flatMap firstRowBlockSlice ++ firstRTail72 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR71 firstRTail72 71 firstPortCover71 firstSliceAt71
#print axioms firstPortCover72

theorem firstPortCover73 : (List.range 73).flatMap firstRowBlockSlice ++ firstRTail73 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR72 firstRTail73 72 firstPortCover72 firstSliceAt72
#print axioms firstPortCover73

theorem firstPortCover74 : (List.range 74).flatMap firstRowBlockSlice ++ firstRTail74 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR73 firstRTail74 73 firstPortCover73 firstSliceAt73
#print axioms firstPortCover74

theorem firstPortCover75 : (List.range 75).flatMap firstRowBlockSlice ++ firstRTail75 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR74 firstRTail75 74 firstPortCover74 firstSliceAt74
#print axioms firstPortCover75

theorem firstPortCover76 : (List.range 76).flatMap firstRowBlockSlice ++ firstRTail76 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR75 firstRTail76 75 firstPortCover75 firstSliceAt75
#print axioms firstPortCover76

theorem firstPortCover77 : (List.range 77).flatMap firstRowBlockSlice ++ firstRTail77 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR76 firstRTail77 76 firstPortCover76 firstSliceAt76
#print axioms firstPortCover77

theorem firstPortCover78 : (List.range 78).flatMap firstRowBlockSlice ++ firstRTail78 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR77 firstRTail78 77 firstPortCover77 firstSliceAt77
#print axioms firstPortCover78

theorem firstPortCover79 : (List.range 79).flatMap firstRowBlockSlice ++ firstRTail79 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR78 firstRTail79 78 firstPortCover78 firstSliceAt78
#print axioms firstPortCover79

theorem firstPortCover80 : (List.range 80).flatMap firstRowBlockSlice ++ firstRTail80 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR79 firstRTail80 79 firstPortCover79 firstSliceAt79
#print axioms firstPortCover80

theorem firstPortCover81 : (List.range 81).flatMap firstRowBlockSlice ++ firstRTail81 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR80 firstRTail81 80 firstPortCover80 firstSliceAt80
#print axioms firstPortCover81

theorem firstPortCover82 : (List.range 82).flatMap firstRowBlockSlice ++ firstRTail82 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR81 firstRTail82 81 firstPortCover81 firstSliceAt81
#print axioms firstPortCover82

theorem firstPortCover83 : (List.range 83).flatMap firstRowBlockSlice ++ firstRTail83 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR82 firstRTail83 82 firstPortCover82 firstSliceAt82
#print axioms firstPortCover83

theorem firstPortCover84 : (List.range 84).flatMap firstRowBlockSlice ++ firstRTail84 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR83 firstRTail84 83 firstPortCover83 firstSliceAt83
#print axioms firstPortCover84

theorem firstPortCover85 : (List.range 85).flatMap firstRowBlockSlice ++ firstRTail85 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR84 firstRTail85 84 firstPortCover84 firstSliceAt84
#print axioms firstPortCover85

theorem firstPortCover86 : (List.range 86).flatMap firstRowBlockSlice ++ firstRTail86 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR85 firstRTail86 85 firstPortCover85 firstSliceAt85
#print axioms firstPortCover86

theorem firstPortCover87 : (List.range 87).flatMap firstRowBlockSlice ++ firstRTail87 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR86 firstRTail87 86 firstPortCover86 firstSliceAt86
#print axioms firstPortCover87

theorem firstPortCover88 : (List.range 88).flatMap firstRowBlockSlice ++ firstRTail88 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR87 firstRTail88 87 firstPortCover87 firstSliceAt87
#print axioms firstPortCover88

theorem firstPortCover89 : (List.range 89).flatMap firstRowBlockSlice ++ firstRTail89 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR88 firstRTail89 88 firstPortCover88 firstSliceAt88
#print axioms firstPortCover89

theorem firstPortCover90 : (List.range 90).flatMap firstRowBlockSlice ++ firstRTail90 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR89 firstRTail90 89 firstPortCover89 firstSliceAt89
#print axioms firstPortCover90

theorem firstPortCover91 : (List.range 91).flatMap firstRowBlockSlice ++ firstRTail91 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR90 firstRTail91 90 firstPortCover90 firstSliceAt90
#print axioms firstPortCover91

theorem firstPortCover92 : (List.range 92).flatMap firstRowBlockSlice ++ firstRTail92 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR91 firstRTail92 91 firstPortCover91 firstSliceAt91
#print axioms firstPortCover92

theorem firstPortCover93 : (List.range 93).flatMap firstRowBlockSlice ++ firstRTail93 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR92 firstRTail93 92 firstPortCover92 firstSliceAt92
#print axioms firstPortCover93

theorem firstPortCover94 : (List.range 94).flatMap firstRowBlockSlice ++ firstRTail94 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR93 firstRTail94 93 firstPortCover93 firstSliceAt93
#print axioms firstPortCover94

theorem firstPortCover95 : (List.range 95).flatMap firstRowBlockSlice ++ firstRTail95 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR94 firstRTail95 94 firstPortCover94 firstSliceAt94
#print axioms firstPortCover95

theorem firstPortCover96 : (List.range 96).flatMap firstRowBlockSlice ++ firstRTail96 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR95 firstRTail96 95 firstPortCover95 firstSliceAt95
#print axioms firstPortCover96

theorem firstPortCover97 : (List.range 97).flatMap firstRowBlockSlice ++ firstRTail97 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR96 firstRTail97 96 firstPortCover96 firstSliceAt96
#print axioms firstPortCover97

theorem firstPortCover98 : (List.range 98).flatMap firstRowBlockSlice ++ firstRTail98 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR97 firstRTail98 97 firstPortCover97 firstSliceAt97
#print axioms firstPortCover98

theorem firstPortCover99 : (List.range 99).flatMap firstRowBlockSlice ++ firstRTail99 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR98 firstRTail99 98 firstPortCover98 firstSliceAt98
#print axioms firstPortCover99

theorem firstPortCover100 : (List.range 100).flatMap firstRowBlockSlice ++ firstRTail100 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR99 firstRTail100 99 firstPortCover99 firstSliceAt99
#print axioms firstPortCover100

theorem firstPortCover101 : (List.range 101).flatMap firstRowBlockSlice ++ firstRTail101 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR100 firstRTail101 100 firstPortCover100 firstSliceAt100
#print axioms firstPortCover101

theorem firstPortCover102 : (List.range 102).flatMap firstRowBlockSlice ++ firstRTail102 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR101 firstRTail102 101 firstPortCover101 firstSliceAt101
#print axioms firstPortCover102

theorem firstPortCover103 : (List.range 103).flatMap firstRowBlockSlice ++ firstRTail103 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR102 firstRTail103 102 firstPortCover102 firstSliceAt102
#print axioms firstPortCover103

theorem firstPortCover104 : (List.range 104).flatMap firstRowBlockSlice ++ firstRTail104 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR103 firstRTail104 103 firstPortCover103 firstSliceAt103
#print axioms firstPortCover104

theorem firstPortCover105 : (List.range 105).flatMap firstRowBlockSlice ++ firstRTail105 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR104 firstRTail105 104 firstPortCover104 firstSliceAt104
#print axioms firstPortCover105

theorem firstPortCover106 : (List.range 106).flatMap firstRowBlockSlice ++ firstRTail106 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR105 firstRTail106 105 firstPortCover105 firstSliceAt105
#print axioms firstPortCover106

theorem firstPortCover107 : (List.range 107).flatMap firstRowBlockSlice ++ firstRTail107 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR106 firstRTail107 106 firstPortCover106 firstSliceAt106
#print axioms firstPortCover107

theorem firstPortCover108 : (List.range 108).flatMap firstRowBlockSlice ++ firstRTail108 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR107 firstRTail108 107 firstPortCover107 firstSliceAt107
#print axioms firstPortCover108

theorem firstPortCover109 : (List.range 109).flatMap firstRowBlockSlice ++ firstRTail109 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR108 firstRTail109 108 firstPortCover108 firstSliceAt108
#print axioms firstPortCover109

theorem firstPortCover110 : (List.range 110).flatMap firstRowBlockSlice ++ firstRTail110 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR109 firstRTail110 109 firstPortCover109 firstSliceAt109
#print axioms firstPortCover110

theorem firstPortCover111 : (List.range 111).flatMap firstRowBlockSlice ++ firstRTail111 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR110 firstRTail111 110 firstPortCover110 firstSliceAt110
#print axioms firstPortCover111

theorem firstPortCover112 : (List.range 112).flatMap firstRowBlockSlice ++ firstRTail112 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR111 firstRTail112 111 firstPortCover111 firstSliceAt111
#print axioms firstPortCover112

theorem firstPortCover113 : (List.range 113).flatMap firstRowBlockSlice ++ firstRTail113 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR112 firstRTail113 112 firstPortCover112 firstSliceAt112
#print axioms firstPortCover113

theorem firstPortCover114 : (List.range 114).flatMap firstRowBlockSlice ++ firstRTail114 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR113 firstRTail114 113 firstPortCover113 firstSliceAt113
#print axioms firstPortCover114

theorem firstPortCover115 : (List.range 115).flatMap firstRowBlockSlice ++ firstRTail115 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR114 firstRTail115 114 firstPortCover114 firstSliceAt114
#print axioms firstPortCover115

theorem firstPortCover116 : (List.range 116).flatMap firstRowBlockSlice ++ firstRTail116 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR115 firstRTail116 115 firstPortCover115 firstSliceAt115
#print axioms firstPortCover116

theorem firstPortCover117 : (List.range 117).flatMap firstRowBlockSlice ++ firstRTail117 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR116 firstRTail117 116 firstPortCover116 firstSliceAt116
#print axioms firstPortCover117

theorem firstPortCover118 : (List.range 118).flatMap firstRowBlockSlice ++ firstRTail118 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR117 firstRTail118 117 firstPortCover117 firstSliceAt117
#print axioms firstPortCover118

theorem firstPortCover119 : (List.range 119).flatMap firstRowBlockSlice ++ firstRTail119 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR118 firstRTail119 118 firstPortCover118 firstSliceAt118
#print axioms firstPortCover119

theorem firstPortCover120 : (List.range 120).flatMap firstRowBlockSlice ++ firstRTail120 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR119 firstRTail120 119 firstPortCover119 firstSliceAt119
#print axioms firstPortCover120

theorem firstPortCover121 : (List.range 121).flatMap firstRowBlockSlice ++ firstRTail121 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR120 firstRTail121 120 firstPortCover120 firstSliceAt120
#print axioms firstPortCover121

theorem firstPortCover122 : (List.range 122).flatMap firstRowBlockSlice ++ firstRTail122 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR121 firstRTail122 121 firstPortCover121 firstSliceAt121
#print axioms firstPortCover122

theorem firstPortCover123 : (List.range 123).flatMap firstRowBlockSlice ++ firstRTail123 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR122 firstRTail123 122 firstPortCover122 firstSliceAt122
#print axioms firstPortCover123

theorem firstPortCover124 : (List.range 124).flatMap firstRowBlockSlice ++ firstRTail124 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR123 firstRTail124 123 firstPortCover123 firstSliceAt123
#print axioms firstPortCover124

theorem firstPortCover125 : (List.range 125).flatMap firstRowBlockSlice ++ firstRTail125 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR124 firstRTail125 124 firstPortCover124 firstSliceAt124
#print axioms firstPortCover125

theorem firstPortCover126 : (List.range 126).flatMap firstRowBlockSlice ++ firstRTail126 = firstRowAt := firstCoverStep firstRowBlockSlice firstRowAt firstR125 firstRTail126 125 firstPortCover125 firstSliceAt125
#print axioms firstPortCover126

end Conjectures.Erdos.P931.FourThree
