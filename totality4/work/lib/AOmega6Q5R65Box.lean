/-
  lib/AOmega6Q5R65Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R65 above the chunks (112 inner nodes, 0 holes, 112 chunks in 8 modules, 150296 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R65C00
import lib.AOmega6Q5R65C01
import lib.AOmega6Q5R65C02
import lib.AOmega6Q5R65C03
import lib.AOmega6Q5R65C04
import lib.AOmega6Q5R65C05
import lib.AOmega6Q5R65C06
import lib.AOmega6Q5R65C07

set_option maxRecDepth 100000

namespace LibAOmega6Q5R65Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R65C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨32, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R65C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R65C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨32, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R65C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R65C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨32, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R65C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R65C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨32, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R65C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R65C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨32, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R65C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R65C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨32, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R65C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R65C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨32, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R65C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R65C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨32, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R65C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R65C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨32, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R65C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R65C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨32, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R65C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R65C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨32, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R65C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R65C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨32, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R65C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R65C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨32, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R65C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R65C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨32, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R65C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R65C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨32, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R65C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R65C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨32, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R65C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R65C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨32, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R65C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R65C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨32, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R65C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R65C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨32, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R65C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R65C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨32, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R65C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R65C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨32, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R65C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R65C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨32, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R65C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R65C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨32, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R65C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R65C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨32, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R65C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R65C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨32, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R65C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R65C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨32, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R65C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R65C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨32, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R65C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R65C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨32, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R65C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R65C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨32, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R65C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R65C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨32, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R65C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R65C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨32, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R65C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R65C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨32, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R65C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R65C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨32, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R65C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R65C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨32, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R65C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R65C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨32, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R65C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R65C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨32, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R65C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R65C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨32, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R65C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R65C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨32, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R65C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R65C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨32, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R65C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R65C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨32, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R65C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R65C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨32, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R65C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R65C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨32, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R65C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R65C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨32, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R65C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R65C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨32, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R65C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R65C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨32, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R65C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R65C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨32, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R65C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R65C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨32, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R65C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R65C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨32, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R65C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R65C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨32, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R65C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R65C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨32, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R65C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R65C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨32, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R65C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R65C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨32, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R65C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R65C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨32, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R65C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R65C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨32, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R65C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R65C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨32, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R65C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R65C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨32, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R65C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R65C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨32, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R65C00.ok113

def hc117 : HCert := HCert.base LibAOmega6Q5R65C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, (some 177), 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R65C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R65C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R65C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R65C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, (some 1)⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R65C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R65C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R65C00.ok123

def hc126 : HCert := HCert.base LibAOmega6Q5R65C00.c126
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, (some 1)⟩, ⟨178, none, 1, none⟩] hc126 = true := base_okH LibAOmega6Q5R65C00.ok126

def hc128 : HCert := HCert.base LibAOmega6Q5R65C00.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R65C00.ok128

def hc130 : HCert := HCert.base LibAOmega6Q5R65C00.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R65C00.ok130

def hc133 : HCert := HCert.base LibAOmega6Q5R65C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, (some 2)⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R65C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R65C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 3, (some 3)⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R65C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R65C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 2, (some 2)⟩, ⟨178, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R65C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R65C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 3, (some 3)⟩, ⟨178, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R65C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R65C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R65C00.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R65C00.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R65C00.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R65C00.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, (some 4)⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R65C00.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R65C00.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 5, (some 5)⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R65C00.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R65C00.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 4, (some 4)⟩, ⟨178, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R65C00.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R65C00.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 5, (some 5)⟩, ⟨178, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R65C00.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R65C00.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R65C00.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R65C00.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R65C00.ok155

def hc158 : HCert := HCert.base LibAOmega6Q5R65C01.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨178, none, 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R65C01.ok158

def hc159 : HCert := HCert.base LibAOmega6Q5R65C02.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨172, (some 172), 7, none⟩, ⟨178, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R65C02.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R65C02.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 7, (some 7)⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R65C02.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R65C03.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨178, none, 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R65C03.ok163

def hc164 : HCert := HCert.base LibAOmega6Q5R65C04.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨178, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R65C04.ok164

def hc165 : HCert := HCert.base LibAOmega6Q5R65C04.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R65C04.ok165

def hc166 : HCert := HCert.base LibAOmega6Q5R65C04.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R65C04.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R65C04.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨32, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R65C04.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R65C04.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨32, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R65C04.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R65C04.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨32, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R65C04.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R65C04.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨32, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R65C04.ok174

def hc176 : HCert := HCert.base LibAOmega6Q5R65C04.c176
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨32, none, 1, none⟩] hc176 = true := base_okH LibAOmega6Q5R65C04.ok176

def hc178 : HCert := HCert.base LibAOmega6Q5R65C04.c178
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨32, none, 1, none⟩] hc178 = true := base_okH LibAOmega6Q5R65C04.ok178

def hc180 : HCert := HCert.base LibAOmega6Q5R65C04.c180
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨32, none, 1, none⟩] hc180 = true := base_okH LibAOmega6Q5R65C04.ok180

def hc182 : HCert := HCert.base LibAOmega6Q5R65C05.c182
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨32, none, 1, none⟩] hc182 = true := base_okH LibAOmega6Q5R65C05.ok182

def hc184 : HCert := HCert.base LibAOmega6Q5R65C05.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨32, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R65C05.ok184

def hc186 : HCert := HCert.base LibAOmega6Q5R65C05.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨32, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R65C05.ok186

def hc188 : HCert := HCert.base LibAOmega6Q5R65C05.c188
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨32, none, 1, none⟩] hc188 = true := base_okH LibAOmega6Q5R65C05.ok188

def hc190 : HCert := HCert.base LibAOmega6Q5R65C05.c190
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨32, none, 1, none⟩] hc190 = true := base_okH LibAOmega6Q5R65C05.ok190

def hc192 : HCert := HCert.base LibAOmega6Q5R65C05.c192
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨32, none, 1, none⟩] hc192 = true := base_okH LibAOmega6Q5R65C05.ok192

def hc194 : HCert := HCert.base LibAOmega6Q5R65C05.c194
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨32, none, 1, none⟩] hc194 = true := base_okH LibAOmega6Q5R65C05.ok194

def hc196 : HCert := HCert.base LibAOmega6Q5R65C05.c196
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨32, none, 1, none⟩] hc196 = true := base_okH LibAOmega6Q5R65C05.ok196

def hc198 : HCert := HCert.base LibAOmega6Q5R65C05.c198
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨32, none, 1, none⟩] hc198 = true := base_okH LibAOmega6Q5R65C05.ok198

def hc200 : HCert := HCert.base LibAOmega6Q5R65C05.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨32, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R65C05.ok200

def hc202 : HCert := HCert.base LibAOmega6Q5R65C05.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨32, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R65C05.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R65C05.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨32, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R65C05.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R65C06.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨32, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R65C06.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R65C06.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨32, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R65C06.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R65C06.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨32, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R65C06.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R65C06.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨32, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R65C06.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R65C06.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨32, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R65C06.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R65C06.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨32, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R65C06.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R65C06.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨32, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R65C06.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R65C06.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨32, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R65C06.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R65C06.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨32, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R65C06.ok222

def hc223 : HCert := HCert.base LibAOmega6Q5R65C07.c223
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨251, none, 1, none⟩, ⟨32, none, 1, none⟩] hc223 = true := base_okH LibAOmega6Q5R65C07.ok223

def hc157 : HCert := HCert.splitE 4 6 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc157 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 4 6 hc158 hc159 (by decide) hok158 hok159

def hc162 : HCert := HCert.splitE 4 6 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc162 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 4 6 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitE 3 7 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc160 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 3 7 hc161 hc162 (by decide) hok161 hok162

def hc156 : HCert := HCert.splitE 3 6 hc157 hc160
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc156 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 3 6 hc157 hc160 (by decide) hok157 hok160

def hc154 : HCert := HCert.splitE 0 7 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc154 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 0 7 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitE 0 6 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc152 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 0 6 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitE 4 5 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩] hc150 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩] 4 5 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitE 4 4 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc148 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] 4 4 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitE 3 5 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc146 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] 3 5 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitE 3 4 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc144 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] 3 4 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitE 0 5 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc142 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] 0 5 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitE 0 4 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc140 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] 0 4 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitE 4 3 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨178, none, 1, none⟩] hc138 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨178, none, 1, none⟩] 4 3 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitE 4 2 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc136 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 4 2 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitE 3 3 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc134 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 3 3 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitE 3 2 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc132 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 3 2 hc133 hc134 (by decide) hok133 hok134

def hc131 : HCert := HCert.splitE 1 2 hc132 hc165
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc131 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 1 2 hc132 hc165 (by decide) hok132 hok165

def hc129 : HCert := HCert.splitE 0 3 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc129 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 0 3 hc130 hc131 (by decide) hok130 hok131

def hc127 : HCert := HCert.splitE 0 2 hc128 hc129
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc127 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 0 2 hc128 hc129 (by decide) hok128 hok129

def hc125 : HCert := HCert.splitE 4 1 hc126 hc127
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc125 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] 4 1 hc126 hc127 (by decide) hok126 hok127

def hc124 : HCert := HCert.splitE 2 1 hc125 hc166
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc124 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] 2 1 hc125 hc166 (by decide) hok125 hok166

def hc122 : HCert := HCert.splitE 1 1 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc122 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] 1 1 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitE 3 1 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc120 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] 3 1 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitE 0 1 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc118 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] 0 1 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 5 177 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩] 5 177 hc117 hc118 (by decide) hok117 hok118

def hc115 : HCert := HCert.tight 4 hc116
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨32, none, 1, none⟩] hc115 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨32, none, 1, none⟩] 4 hc116 (by decide) hok116

def hc221 : HCert := HCert.splitP 4 250 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨250, none, 1, none⟩, ⟨32, none, 1, none⟩] hc221 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨250, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 250 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitP 4 249 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨241, none, 1, none⟩, ⟨32, none, 1, none⟩] hc219 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨241, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 249 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitP 4 240 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨240, none, 1, none⟩, ⟨32, none, 1, none⟩] hc217 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨240, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 240 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitP 4 239 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨239, none, 1, none⟩, ⟨32, none, 1, none⟩] hc215 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨239, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 239 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitP 4 238 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨238, none, 1, none⟩, ⟨32, none, 1, none⟩] hc213 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨238, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 238 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitP 4 237 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨233, none, 1, none⟩, ⟨32, none, 1, none⟩] hc211 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨233, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 237 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitP 4 232 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨232, none, 1, none⟩, ⟨32, none, 1, none⟩] hc209 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨232, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 232 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitP 4 231 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨229, none, 1, none⟩, ⟨32, none, 1, none⟩] hc207 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨229, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 231 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitP 4 228 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨228, none, 1, none⟩, ⟨32, none, 1, none⟩] hc205 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨228, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 228 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitP 4 227 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨227, none, 1, none⟩, ⟨32, none, 1, none⟩] hc203 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨227, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 227 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitP 4 226 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨226, none, 1, none⟩, ⟨32, none, 1, none⟩] hc201 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨226, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 226 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitP 4 225 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨223, none, 1, none⟩, ⟨32, none, 1, none⟩] hc199 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨223, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 225 hc200 hc201 (by decide) hok200 hok201

def hc197 : HCert := HCert.splitP 4 222 hc198 hc199
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨222, none, 1, none⟩, ⟨32, none, 1, none⟩] hc197 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨222, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 222 hc198 hc199 (by decide) hok198 hok199

def hc195 : HCert := HCert.splitP 4 221 hc196 hc197
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨211, none, 1, none⟩, ⟨32, none, 1, none⟩] hc195 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨211, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 221 hc196 hc197 (by decide) hok196 hok197

def hc193 : HCert := HCert.splitP 4 210 hc194 hc195
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨210, none, 1, none⟩, ⟨32, none, 1, none⟩] hc193 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨210, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 210 hc194 hc195 (by decide) hok194 hok195

def hc191 : HCert := HCert.splitP 4 209 hc192 hc193
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨199, none, 1, none⟩, ⟨32, none, 1, none⟩] hc191 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨199, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 209 hc192 hc193 (by decide) hok192 hok193

def hc189 : HCert := HCert.splitP 4 198 hc190 hc191
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨198, none, 1, none⟩, ⟨32, none, 1, none⟩] hc189 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨198, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 198 hc190 hc191 (by decide) hok190 hok191

def hc187 : HCert := HCert.splitP 4 197 hc188 hc189
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨197, none, 1, none⟩, ⟨32, none, 1, none⟩] hc187 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨197, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 197 hc188 hc189 (by decide) hok188 hok189

def hc185 : HCert := HCert.splitP 4 196 hc186 hc187
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨196, none, 1, none⟩, ⟨32, none, 1, none⟩] hc185 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨196, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 196 hc186 hc187 (by decide) hok186 hok187

def hc183 : HCert := HCert.splitP 4 195 hc184 hc185
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨193, none, 1, none⟩, ⟨32, none, 1, none⟩] hc183 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨193, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 195 hc184 hc185 (by decide) hok184 hok185

def hc181 : HCert := HCert.splitP 4 192 hc182 hc183
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨192, none, 1, none⟩, ⟨32, none, 1, none⟩] hc181 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨192, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 192 hc182 hc183 (by decide) hok182 hok183

def hc179 : HCert := HCert.splitP 4 191 hc180 hc181
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨191, none, 1, none⟩, ⟨32, none, 1, none⟩] hc179 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨191, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 191 hc180 hc181 (by decide) hok180 hok181

def hc177 : HCert := HCert.splitP 4 190 hc178 hc179
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨190, none, 1, none⟩, ⟨32, none, 1, none⟩] hc177 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨190, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 190 hc178 hc179 (by decide) hok178 hok179

def hc175 : HCert := HCert.splitP 4 189 hc176 hc177
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨181, none, 1, none⟩, ⟨32, none, 1, none⟩] hc175 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨181, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 189 hc176 hc177 (by decide) hok176 hok177

def hc173 : HCert := HCert.splitP 4 180 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨180, none, 1, none⟩, ⟨32, none, 1, none⟩] hc173 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨180, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 180 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitP 4 179 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨179, none, 1, none⟩, ⟨32, none, 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨179, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 179 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitP 4 178 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨178, none, 1, none⟩, ⟨32, none, 1, none⟩] hc169 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨178, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 178 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitP 4 177 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨173, none, 1, none⟩, ⟨32, none, 1, none⟩] hc167 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨173, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 177 hc168 hc169 (by decide) hok168 hok169

def hc114 : HCert := HCert.splitP 4 172 hc115 hc167
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, none, 1, none⟩, ⟨32, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨172, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 172 hc115 hc167 (by decide) hok115 hok167

def hc112 : HCert := HCert.splitP 4 171 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨167, none, 1, none⟩, ⟨32, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨167, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 171 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 166 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨166, none, 1, none⟩, ⟨32, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨166, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 166 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 165 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨163, none, 1, none⟩, ⟨32, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨163, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 165 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 162 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨162, none, 1, none⟩, ⟨32, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨162, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 162 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 161 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨157, none, 1, none⟩, ⟨32, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨157, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 161 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 156 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨156, none, 1, none⟩, ⟨32, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨156, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 156 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 155 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨151, none, 1, none⟩, ⟨32, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨151, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 155 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 150 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨150, none, 1, none⟩, ⟨32, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨150, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 150 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 149 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨149, none, 1, none⟩, ⟨32, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨149, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 149 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 148 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨148, none, 1, none⟩, ⟨32, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨148, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 148 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 147 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨139, none, 1, none⟩, ⟨32, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨139, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 147 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 138 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨138, none, 1, none⟩, ⟨32, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨138, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 138 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 137 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨137, none, 1, none⟩, ⟨32, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨137, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 137 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 136 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨136, none, 1, none⟩, ⟨32, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨136, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 136 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 135 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨131, none, 1, none⟩, ⟨32, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨131, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 135 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 130 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨130, none, 1, none⟩, ⟨32, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨130, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 130 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 129 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨127, none, 1, none⟩, ⟨32, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨127, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 129 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 126 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨126, none, 1, none⟩, ⟨32, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨126, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 126 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 125 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨113, none, 1, none⟩, ⟨32, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨113, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 125 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 112 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨112, none, 1, none⟩, ⟨32, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨112, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 112 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 111 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨109, none, 1, none⟩, ⟨32, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨109, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 111 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 108 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨108, none, 1, none⟩, ⟨32, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨108, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 108 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 107 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨107, none, 1, none⟩, ⟨32, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨107, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 107 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 106 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨106, none, 1, none⟩, ⟨32, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨106, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 106 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 105 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨103, none, 1, none⟩, ⟨32, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨103, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 105 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 102 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨102, none, 1, none⟩, ⟨32, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨102, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 102 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 101 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨101, none, 1, none⟩, ⟨32, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨101, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 101 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 100 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨100, none, 1, none⟩, ⟨32, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨100, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 100 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 99 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨97, none, 1, none⟩, ⟨32, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨97, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 99 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 96 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨96, none, 1, none⟩, ⟨32, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨96, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 96 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 95 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨89, none, 1, none⟩, ⟨32, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨89, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 95 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 88 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨88, none, 1, none⟩, ⟨32, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨88, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 88 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 87 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨83, none, 1, none⟩, ⟨32, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨83, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 87 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 82 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨82, none, 1, none⟩, ⟨32, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨82, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 82 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 81 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨79, none, 1, none⟩, ⟨32, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨79, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 81 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 78 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨78, none, 1, none⟩, ⟨32, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨78, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 78 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 77 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨73, none, 1, none⟩, ⟨32, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨73, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 77 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 72 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨72, none, 1, none⟩, ⟨32, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨72, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 72 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 71 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨71, none, 1, none⟩, ⟨32, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨71, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 71 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 70 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨70, none, 1, none⟩, ⟨32, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨70, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 70 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 69 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨67, none, 1, none⟩, ⟨32, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨67, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 69 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 66 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨66, none, 1, none⟩, ⟨32, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨66, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 66 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 65 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨61, none, 1, none⟩, ⟨32, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨61, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 65 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 60 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, none, 1, none⟩, ⟨32, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 60 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 59 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨59, none, 1, none⟩, ⟨32, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨59, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 59 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 58 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨58, none, 1, none⟩, ⟨32, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨58, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 58 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 57 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨53, none, 1, none⟩, ⟨32, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨53, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 57 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 52 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, none, 1, none⟩, ⟨32, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 52 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 51 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨47, none, 1, none⟩, ⟨32, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨47, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 51 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 46 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨46, none, 1, none⟩, ⟨32, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨46, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 46 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 45 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨43, none, 1, none⟩, ⟨32, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨43, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 45 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 42 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, none, 1, none⟩, ⟨32, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 42 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 41 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨41, none, 1, none⟩, ⟨32, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨41, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 41 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 40 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, none, 1, none⟩, ⟨32, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 40 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 39 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨37, none, 1, none⟩, ⟨32, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨37, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 39 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 36 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 36 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 35 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 35 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R65Box

#print axioms LibAOmega6Q5R65Box.cert_ok

#print axioms LibAOmega6Q5R65Box.hok1
#print axioms LibAOmega6Q5R65Box.hok3
#print axioms LibAOmega6Q5R65Box.hok5
#print axioms LibAOmega6Q5R65Box.hok7
#print axioms LibAOmega6Q5R65Box.hok9
#print axioms LibAOmega6Q5R65Box.hok11
#print axioms LibAOmega6Q5R65Box.hok13
#print axioms LibAOmega6Q5R65Box.hok15
#print axioms LibAOmega6Q5R65Box.hok17
#print axioms LibAOmega6Q5R65Box.hok19
#print axioms LibAOmega6Q5R65Box.hok21
#print axioms LibAOmega6Q5R65Box.hok23
#print axioms LibAOmega6Q5R65Box.hok25
#print axioms LibAOmega6Q5R65Box.hok27
#print axioms LibAOmega6Q5R65Box.hok29
#print axioms LibAOmega6Q5R65Box.hok31
#print axioms LibAOmega6Q5R65Box.hok33
#print axioms LibAOmega6Q5R65Box.hok35
#print axioms LibAOmega6Q5R65Box.hok37
#print axioms LibAOmega6Q5R65Box.hok39
#print axioms LibAOmega6Q5R65Box.hok41
#print axioms LibAOmega6Q5R65Box.hok43
#print axioms LibAOmega6Q5R65Box.hok45
#print axioms LibAOmega6Q5R65Box.hok47
#print axioms LibAOmega6Q5R65Box.hok49
#print axioms LibAOmega6Q5R65Box.hok51
#print axioms LibAOmega6Q5R65Box.hok53
#print axioms LibAOmega6Q5R65Box.hok55
#print axioms LibAOmega6Q5R65Box.hok57
#print axioms LibAOmega6Q5R65Box.hok59
#print axioms LibAOmega6Q5R65Box.hok61
#print axioms LibAOmega6Q5R65Box.hok63
#print axioms LibAOmega6Q5R65Box.hok65
#print axioms LibAOmega6Q5R65Box.hok67
#print axioms LibAOmega6Q5R65Box.hok69
#print axioms LibAOmega6Q5R65Box.hok71
#print axioms LibAOmega6Q5R65Box.hok73
#print axioms LibAOmega6Q5R65Box.hok75
#print axioms LibAOmega6Q5R65Box.hok77
#print axioms LibAOmega6Q5R65Box.hok79
#print axioms LibAOmega6Q5R65Box.hok81
#print axioms LibAOmega6Q5R65Box.hok83
#print axioms LibAOmega6Q5R65Box.hok85
#print axioms LibAOmega6Q5R65Box.hok87
#print axioms LibAOmega6Q5R65Box.hok89
#print axioms LibAOmega6Q5R65Box.hok91
#print axioms LibAOmega6Q5R65Box.hok93
#print axioms LibAOmega6Q5R65Box.hok95
#print axioms LibAOmega6Q5R65Box.hok97
#print axioms LibAOmega6Q5R65Box.hok99
#print axioms LibAOmega6Q5R65Box.hok101
#print axioms LibAOmega6Q5R65Box.hok103
#print axioms LibAOmega6Q5R65Box.hok105
#print axioms LibAOmega6Q5R65Box.hok107
#print axioms LibAOmega6Q5R65Box.hok109
#print axioms LibAOmega6Q5R65Box.hok111
#print axioms LibAOmega6Q5R65Box.hok113
#print axioms LibAOmega6Q5R65Box.hok117
#print axioms LibAOmega6Q5R65Box.hok119
#print axioms LibAOmega6Q5R65Box.hok121
#print axioms LibAOmega6Q5R65Box.hok123
#print axioms LibAOmega6Q5R65Box.hok126
#print axioms LibAOmega6Q5R65Box.hok128
#print axioms LibAOmega6Q5R65Box.hok130
#print axioms LibAOmega6Q5R65Box.hok133
#print axioms LibAOmega6Q5R65Box.hok135
#print axioms LibAOmega6Q5R65Box.hok137
#print axioms LibAOmega6Q5R65Box.hok139
#print axioms LibAOmega6Q5R65Box.hok141
#print axioms LibAOmega6Q5R65Box.hok143
#print axioms LibAOmega6Q5R65Box.hok145
#print axioms LibAOmega6Q5R65Box.hok147
#print axioms LibAOmega6Q5R65Box.hok149
#print axioms LibAOmega6Q5R65Box.hok151
#print axioms LibAOmega6Q5R65Box.hok153
#print axioms LibAOmega6Q5R65Box.hok155
#print axioms LibAOmega6Q5R65Box.hok158
#print axioms LibAOmega6Q5R65Box.hok159
#print axioms LibAOmega6Q5R65Box.hok161
#print axioms LibAOmega6Q5R65Box.hok163
#print axioms LibAOmega6Q5R65Box.hok164
#print axioms LibAOmega6Q5R65Box.hok165
#print axioms LibAOmega6Q5R65Box.hok166
#print axioms LibAOmega6Q5R65Box.hok168
#print axioms LibAOmega6Q5R65Box.hok170
#print axioms LibAOmega6Q5R65Box.hok172
#print axioms LibAOmega6Q5R65Box.hok174
#print axioms LibAOmega6Q5R65Box.hok176
#print axioms LibAOmega6Q5R65Box.hok178
#print axioms LibAOmega6Q5R65Box.hok180
#print axioms LibAOmega6Q5R65Box.hok182
#print axioms LibAOmega6Q5R65Box.hok184
#print axioms LibAOmega6Q5R65Box.hok186
#print axioms LibAOmega6Q5R65Box.hok188
#print axioms LibAOmega6Q5R65Box.hok190
#print axioms LibAOmega6Q5R65Box.hok192
#print axioms LibAOmega6Q5R65Box.hok194
#print axioms LibAOmega6Q5R65Box.hok196
#print axioms LibAOmega6Q5R65Box.hok198
#print axioms LibAOmega6Q5R65Box.hok200
#print axioms LibAOmega6Q5R65Box.hok202
#print axioms LibAOmega6Q5R65Box.hok204
#print axioms LibAOmega6Q5R65Box.hok206
#print axioms LibAOmega6Q5R65Box.hok208
#print axioms LibAOmega6Q5R65Box.hok210
#print axioms LibAOmega6Q5R65Box.hok212
#print axioms LibAOmega6Q5R65Box.hok214
#print axioms LibAOmega6Q5R65Box.hok216
#print axioms LibAOmega6Q5R65Box.hok218
#print axioms LibAOmega6Q5R65Box.hok220
#print axioms LibAOmega6Q5R65Box.hok222
#print axioms LibAOmega6Q5R65Box.hok223
#print axioms LibAOmega6Q5R65Box.hok157
#print axioms LibAOmega6Q5R65Box.hok162
#print axioms LibAOmega6Q5R65Box.hok160
#print axioms LibAOmega6Q5R65Box.hok156
#print axioms LibAOmega6Q5R65Box.hok154
#print axioms LibAOmega6Q5R65Box.hok152
#print axioms LibAOmega6Q5R65Box.hok150
#print axioms LibAOmega6Q5R65Box.hok148
#print axioms LibAOmega6Q5R65Box.hok146
#print axioms LibAOmega6Q5R65Box.hok144
#print axioms LibAOmega6Q5R65Box.hok142
#print axioms LibAOmega6Q5R65Box.hok140
#print axioms LibAOmega6Q5R65Box.hok138
#print axioms LibAOmega6Q5R65Box.hok136
#print axioms LibAOmega6Q5R65Box.hok134
#print axioms LibAOmega6Q5R65Box.hok132
#print axioms LibAOmega6Q5R65Box.hok131
#print axioms LibAOmega6Q5R65Box.hok129
#print axioms LibAOmega6Q5R65Box.hok127
#print axioms LibAOmega6Q5R65Box.hok125
#print axioms LibAOmega6Q5R65Box.hok124
#print axioms LibAOmega6Q5R65Box.hok122
#print axioms LibAOmega6Q5R65Box.hok120
#print axioms LibAOmega6Q5R65Box.hok118
#print axioms LibAOmega6Q5R65Box.hok116
#print axioms LibAOmega6Q5R65Box.hok115
#print axioms LibAOmega6Q5R65Box.hok221
#print axioms LibAOmega6Q5R65Box.hok219
#print axioms LibAOmega6Q5R65Box.hok217
#print axioms LibAOmega6Q5R65Box.hok215
#print axioms LibAOmega6Q5R65Box.hok213
#print axioms LibAOmega6Q5R65Box.hok211
#print axioms LibAOmega6Q5R65Box.hok209
#print axioms LibAOmega6Q5R65Box.hok207
#print axioms LibAOmega6Q5R65Box.hok205
#print axioms LibAOmega6Q5R65Box.hok203
#print axioms LibAOmega6Q5R65Box.hok201
#print axioms LibAOmega6Q5R65Box.hok199
#print axioms LibAOmega6Q5R65Box.hok197
#print axioms LibAOmega6Q5R65Box.hok195
#print axioms LibAOmega6Q5R65Box.hok193
#print axioms LibAOmega6Q5R65Box.hok191
#print axioms LibAOmega6Q5R65Box.hok189
#print axioms LibAOmega6Q5R65Box.hok187
#print axioms LibAOmega6Q5R65Box.hok185
#print axioms LibAOmega6Q5R65Box.hok183
#print axioms LibAOmega6Q5R65Box.hok181
#print axioms LibAOmega6Q5R65Box.hok179
#print axioms LibAOmega6Q5R65Box.hok177
#print axioms LibAOmega6Q5R65Box.hok175
#print axioms LibAOmega6Q5R65Box.hok173
#print axioms LibAOmega6Q5R65Box.hok171
#print axioms LibAOmega6Q5R65Box.hok169
#print axioms LibAOmega6Q5R65Box.hok167
#print axioms LibAOmega6Q5R65Box.hok114
#print axioms LibAOmega6Q5R65Box.hok112
#print axioms LibAOmega6Q5R65Box.hok110
#print axioms LibAOmega6Q5R65Box.hok108
#print axioms LibAOmega6Q5R65Box.hok106
#print axioms LibAOmega6Q5R65Box.hok104
#print axioms LibAOmega6Q5R65Box.hok102
#print axioms LibAOmega6Q5R65Box.hok100
#print axioms LibAOmega6Q5R65Box.hok98
#print axioms LibAOmega6Q5R65Box.hok96
#print axioms LibAOmega6Q5R65Box.hok94
#print axioms LibAOmega6Q5R65Box.hok92
#print axioms LibAOmega6Q5R65Box.hok90
#print axioms LibAOmega6Q5R65Box.hok88
#print axioms LibAOmega6Q5R65Box.hok86
#print axioms LibAOmega6Q5R65Box.hok84
#print axioms LibAOmega6Q5R65Box.hok82
#print axioms LibAOmega6Q5R65Box.hok80
#print axioms LibAOmega6Q5R65Box.hok78
#print axioms LibAOmega6Q5R65Box.hok76
#print axioms LibAOmega6Q5R65Box.hok74
#print axioms LibAOmega6Q5R65Box.hok72
#print axioms LibAOmega6Q5R65Box.hok70
#print axioms LibAOmega6Q5R65Box.hok68
#print axioms LibAOmega6Q5R65Box.hok66
#print axioms LibAOmega6Q5R65Box.hok64
#print axioms LibAOmega6Q5R65Box.hok62
#print axioms LibAOmega6Q5R65Box.hok60
#print axioms LibAOmega6Q5R65Box.hok58
#print axioms LibAOmega6Q5R65Box.hok56
#print axioms LibAOmega6Q5R65Box.hok54
#print axioms LibAOmega6Q5R65Box.hok52
#print axioms LibAOmega6Q5R65Box.hok50
#print axioms LibAOmega6Q5R65Box.hok48
#print axioms LibAOmega6Q5R65Box.hok46
#print axioms LibAOmega6Q5R65Box.hok44
#print axioms LibAOmega6Q5R65Box.hok42
#print axioms LibAOmega6Q5R65Box.hok40
#print axioms LibAOmega6Q5R65Box.hok38
#print axioms LibAOmega6Q5R65Box.hok36
#print axioms LibAOmega6Q5R65Box.hok34
#print axioms LibAOmega6Q5R65Box.hok32
#print axioms LibAOmega6Q5R65Box.hok30
#print axioms LibAOmega6Q5R65Box.hok28
#print axioms LibAOmega6Q5R65Box.hok26
#print axioms LibAOmega6Q5R65Box.hok24
#print axioms LibAOmega6Q5R65Box.hok22
#print axioms LibAOmega6Q5R65Box.hok20
#print axioms LibAOmega6Q5R65Box.hok18
#print axioms LibAOmega6Q5R65Box.hok16
#print axioms LibAOmega6Q5R65Box.hok14
#print axioms LibAOmega6Q5R65Box.hok12
#print axioms LibAOmega6Q5R65Box.hok10
#print axioms LibAOmega6Q5R65Box.hok8
#print axioms LibAOmega6Q5R65Box.hok6
#print axioms LibAOmega6Q5R65Box.hok4
#print axioms LibAOmega6Q5R65Box.hok2
#print axioms LibAOmega6Q5R65Box.hok0
